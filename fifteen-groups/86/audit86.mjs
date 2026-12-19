#!/usr/bin/env node
// Independent exact checker in JavaScript for an index-one 5-GDD of type g^15.
// Written from the mathematical definition before reading finder code.

import fs from "node:fs";
import crypto from "node:crypto";

const LINE_RE = /^(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*)){4}$/;

function auditBuffer(buf, g = 86, u = 15) {
  const v = u * g;
  if ((u * (u - 1) * g * g) % 20 !== 0 || ((u - 1) * g) % 4 !== 0) {
    throw new Error(`inadmissible parameters g=${g}, u=${u}`);
  }
  const expectedBlocks = (u * (u - 1) * g * g) / 20;
  const expectedDegree = ((u - 1) * g) / 4;
  const expectedCross = (u * (u - 1) * g * g) / 2;
  const expectedSame = (u * g * (g - 1)) / 2;
  const totalPairs = (v * (v - 1)) / 2;

  if (buf.length === 0) throw new Error("empty file");
  if (buf.includes(0x0d)) throw new Error("CR byte present; LF-only required");
  if (buf[buf.length - 1] !== 0x0a) throw new Error("missing trailing LF");
  for (let i = 0; i < buf.length; i++) {
    const b = buf[i];
    if (b !== 0x0a && b !== 0x20 && (b < 0x30 || b > 0x39)) {
      throw new Error(`illegal non-ASCII/character byte 0x${b.toString(16)} at offset ${i}`);
    }
  }

  const text = buf.toString("ascii");
  const lines = text.slice(0, -1).split("\n");
  if (lines.length !== expectedBlocks) {
    throw new Error(`block count ${lines.length} !== expected ${expectedBlocks}`);
  }

  const degrees = new Int32Array(v);
  const pairCounts = new Uint8Array(totalPairs);
  const rowBase = new Int32Array(v);
  for (let x = 0; x < v; x++) {
    rowBase[x] = (x * (2 * v - x - 1)) / 2 - x - 1;
  }

  let prev = null;
  const blocks = new Array(lines.length);
  for (let idx = 0; idx < lines.length; idx++) {
    const line = lines[idx];
    if (!LINE_RE.test(line)) {
      throw new Error(`line ${idx + 1}: malformed canonical 5-tuple`);
    }
    const parts = line.split(" ").map((s) => Number.parseInt(s, 10));
    const [a, b, c, d, e] = parts;
    if (!(0 <= a && a < b && b < c && c < d && d < e && e < v)) {
      throw new Error(`line ${idx + 1}: points out of range or unsorted: ${line}`);
    }
    if (prev !== null) {
      let cmp = 0;
      for (let k = 0; k < 5; k++) {
        if (parts[k] !== prev[k]) {
          cmp = parts[k] - prev[k];
          break;
        }
      }
      if (cmp <= 0) {
        throw new Error(`line ${idx + 1}: blocks not strictly sorted`);
      }
    }
    prev = parts;
    blocks[idx] = parts;

    let mask = 0;
    for (let k = 0; k < 5; k++) {
      const bit = 1 << (parts[k] % u);
      if (mask & bit) {
        throw new Error(`line ${idx + 1}: duplicate team mod ${u}`);
      }
      mask |= bit;
      degrees[parts[k]]++;
    }

    for (let i = 0; i < 5; i++) {
      const xi = parts[i];
      const base = rowBase[xi];
      for (let j = i + 1; j < 5; j++) {
        const pos = base + parts[j];
        if (pairCounts[pos] === 255) {
          throw new Error(`pair count overflow at (${xi}, ${parts[j]})`);
        }
        pairCounts[pos]++;
      }
    }
  }

  for (let p = 0; p < v; p++) {
    if (degrees[p] !== expectedDegree) {
      throw new Error(`point ${p} has degree ${degrees[p]}, expected ${expectedDegree}`);
    }
  }

  let sameZero = 0;
  let sameNonzero = 0;
  let crossOne = 0;
  let crossZero = 0;
  let crossMulti = 0;
  let pos = 0;
  for (let x = 0; x < v; x++) {
    const gx = x % u;
    for (let y = x + 1; y < v; y++) {
      const cnt = pairCounts[pos++];
      if (gx === y % u) {
        if (cnt === 0) sameZero++;
        else sameNonzero++;
      } else {
        if (cnt === 1) crossOne++;
        else if (cnt === 0) crossZero++;
        else crossMulti++;
      }
    }
  }

  if (pos !== totalPairs) throw new Error("internal pair scan mismatch");
  if (sameNonzero !== 0 || crossZero !== 0 || crossMulti !== 0) {
    throw new Error(
      `pair mismatch: sameNonzero=${sameNonzero}, crossZero=${crossZero}, crossMulti=${crossMulti}`
    );
  }
  if (sameZero !== expectedSame || crossOne !== expectedCross) {
    throw new Error(`pair totals wrong: sameZero=${sameZero}, crossOne=${crossOne}`);
  }

  const sha256 = crypto.createHash("sha256").update(buf).digest("hex");
  return {
    g,
    u,
    v,
    bytes: buf.length,
    sha256,
    blocks: lines.length,
    degree: expectedDegree,
    totalPairs,
    crossPairsOnce: crossOne,
    samePairsAbsent: sameZero,
    _blocks: blocks,
  };
}

function serializeBlocks(blocks) {
  const sorted = blocks
    .map((b) => [...b].sort((x, y) => x - y))
    .sort((a, b) => {
      for (let i = 0; i < 5; i++) if (a[i] !== b[i]) return a[i] - b[i];
      return 0;
    });
  return Buffer.from(sorted.map((b) => b.join(" ")).join("\n") + "\n", "ascii");
}

function runSelftest(buf, blocks, g = 86, u = 15) {
  let rejected = 0;
  function mustReject(name, badBuf) {
    let passed = false;
    try {
      auditBuffer(badBuf, g, u);
      passed = true;
    } catch {
      rejected++;
    }
    if (passed) throw new Error(`selftest failed to reject: ${name}`);
  }

  mustReject("crlf", Buffer.from(buf.toString("ascii").replace("\n", "\r\n"), "ascii"));
  mustReject("no_trailing_lf", buf.subarray(0, buf.length - 1));
  mustReject("drop_last", serializeBlocks(blocks.slice(0, -1)));

  // Team-preserving cross-group trades (5 deterministic cases)
  let foundCross = 0;
  for (let i = 0; i < blocks.length && foundCross < 5; i++) {
    const b1 = blocks[i];
    for (let j = i + 1000; j < blocks.length && foundCross < 5; j += 137) {
      const b2 = blocks[j];
      if (b1.some((p) => b2.includes(p))) continue;
      let shared = null;
      for (const p1 of b1) {
        const p2 = b2.find((q) => q % u === p1 % u);
        if (p2 !== undefined) {
          shared = [p1, p2];
          break;
        }
      }
      if (!shared) continue;
      const [p1, p2] = shared;
      const mut = blocks.slice();
      mut[i] = b1.map((x) => (x === p1 ? p2 : x));
      mut[j] = b2.map((x) => (x === p2 ? p1 : x));
      mustReject(`cross_trade_${foundCross}`, serializeBlocks(mut));
      foundCross++;
    }
  }

  // Teammate-pair trades (5 deterministic cases)
  let foundMate = 0;
  for (let i = 0; i < blocks.length && foundMate < 5; i++) {
    const b1 = blocks[i];
    for (let j = i + 2000; j < blocks.length && foundMate < 5; j += 149) {
      const b2 = blocks[j];
      if (b1.some((p) => b2.includes(p))) continue;
      const commonTeams = b1
        .map((p) => p % u)
        .filter((t) => b2.some((q) => q % u === t));
      if (commonTeams.length < 2) continue;
      const p1 = b1.find((p) => p % u === commonTeams[0]);
      const p2 = b2.find((q) => q % u === commonTeams[1]);
      const mut = blocks.slice();
      mut[i] = b1.map((x) => (x === p1 ? p2 : x));
      mut[j] = b2.map((x) => (x === p2 ? p1 : x));
      mustReject(`teammate_trade_${foundMate}`, serializeBlocks(mut));
      foundMate++;
    }
  }

  return { rejected, crossTrades: foundCross, teammateTrades: foundMate };
}

const args = process.argv.slice(2);
if (args.length < 1) {
  console.error("usage: node audit86.mjs <blocks_file> [g=86] [--selftest]");
  process.exit(2);
}
const filePath = args[0];
let g = 86;
let doSelf = false;
for (const a of args.slice(1)) {
  if (a === "--selftest") doSelf = true;
  else g = Number.parseInt(a, 10);
}

const raw = fs.readFileSync(filePath);
const res = auditBuffer(raw, g);
console.log(`PASS ${filePath}`);
for (const [k, v] of Object.entries(res)) {
  if (k !== "_blocks") console.log(`  ${k}: ${v}`);
}
if (doSelf) {
  const st = runSelftest(raw, res._blocks, g);
  console.log("SELFTEST PASS", JSON.stringify(st));
}
