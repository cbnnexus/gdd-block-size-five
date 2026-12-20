// Independent exact verifier in Node.js for an index-one 5-GDD of type g^15 (default g=14).
// Written strictly from the mathematical definition before reading any finder code.
// Usage: node audit14.mjs <blocks_file> [g=14] [--self-test]

import crypto from "node:crypto";
import fs from "node:fs";

const U = 15;
const K = 5;
const LINE_RE = /^(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*)){4}$/;

function parseStrictBytes(buf, v) {
  if (buf.length === 0) throw new Error("empty file");
  if (buf.includes(0x0d)) throw new Error("CR byte forbidden");
  if (buf[buf.length - 1] !== 0x0a) throw new Error("missing trailing LF");
  for (let i = 0; i < buf.length; i++) {
    const b = buf[i];
    if (!(b === 0x0a || b === 0x20 || (b >= 0x30 && b <= 0x39))) {
      throw new Error(`illegal byte 0x${b.toString(16)} at offset ${i}`);
    }
  }
  const text = buf.subarray(0, buf.length - 1).toString("ascii");
  const lines = text.split("\n");
  const blocks = new Array(lines.length);
  let prev = null;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (!LINE_RE.test(line)) throw new Error(`malformed line ${i + 1}`);
    const nums = line.split(" ").map((s) => Number.parseInt(s, 10));
    if (nums.length !== K) throw new Error(`wrong arity on line ${i + 1}`);
    for (let t = 0; t < K; t++) {
      if (!Number.isInteger(nums[t]) || nums[t] < 0 || nums[t] >= v) {
        throw new Error(`point out of range on line ${i + 1}`);
      }
      if (t > 0 && nums[t - 1] >= nums[t]) {
        throw new Error(`block not strictly increasing on line ${i + 1}`);
      }
    }
    if (prev !== null) {
      let cmp = 0;
      for (let t = 0; t < K; t++) {
        if (prev[t] !== nums[t]) {
          cmp = prev[t] - nums[t];
          break;
        }
      }
      if (cmp === 0) throw new Error(`duplicate block on line ${i + 1}`);
      if (cmp > 0) throw new Error(`blocks not strictly sorted on line ${i + 1}`);
    }
    prev = nums;
    blocks[i] = nums;
  }
  return blocks;
}

function verifyBlocksDirect(blocks, g) {
  if (!Number.isInteger(g) || g <= 0 || g % 2 !== 0) {
    throw new Error(`g must be positive even integer, got ${g}`);
  }
  const v = U * g;
  const expectedBlocks = (21 * g * g) / 2;
  const expectedDeg = (7 * g) / 2;
  const expectedCross = 105 * g * g;
  const expectedSame = (U * g * (g - 1)) / 2;
  const expectedTotal = (v * (v - 1)) / 2;

  if (blocks.length !== expectedBlocks) {
    throw new Error(`wrong block count: got ${blocks.length}, expected ${expectedBlocks}`);
  }

  const seen = new Set();
  const deg = new Int32Array(v);
  const pairCount = new Uint32Array(v * v);

  for (let idx = 0; idx < blocks.length; idx++) {
    const blk = blocks[idx];
    if (blk.length !== K) throw new Error(`block ${idx}: wrong size`);
    let mask = 0;
    for (let i = 0; i < K; i++) {
      const p = blk[i];
      if (!Number.isInteger(p) || p < 0 || p >= v) throw new Error(`block ${idx}: point out of range`);
      if (i > 0 && blk[i - 1] >= p) throw new Error(`block ${idx}: not strictly increasing`);
      const team = p % U;
      if (mask & (1 << team)) throw new Error(`block ${idx}: duplicate team ${team}`);
      mask |= 1 << team;
      deg[p]++;
    }
    const key = blk.join(",");
    if (seen.has(key)) throw new Error(`duplicate block ${key}`);
    seen.add(key);

    for (let i = 0; i < K; i++) {
      const base = blk[i] * v;
      for (let j = i + 1; j < K; j++) {
        pairCount[base + blk[j]]++;
      }
    }
  }

  for (let p = 0; p < v; p++) {
    if (deg[p] !== expectedDeg) {
      throw new Error(`point ${p}: degree ${deg[p]}, expected ${expectedDeg}`);
    }
  }

  let crossOnce = 0;
  let sameZero = 0;
  for (let a = 0; a < v; a++) {
    const base = a * v;
    const ta = a % U;
    for (let b = a + 1; b < v; b++) {
      const cnt = pairCount[base + b];
      if (ta === b % U) {
        if (cnt !== 0) throw new Error(`teammate pair (${a},${b}) covered ${cnt} times`);
        sameZero++;
      } else {
        if (cnt !== 1) throw new Error(`cross-team pair (${a},${b}) covered ${cnt} times`);
        crossOnce++;
      }
    }
  }

  if (crossOnce !== expectedCross || sameZero !== expectedSame || crossOnce + sameZero !== expectedTotal) {
    throw new Error("pair totals mismatch");
  }
  return { v, blocks: blocks.length, degree: expectedDeg, totalPairs: expectedTotal, crossOnce, sameZero };
}

function verifyRaw(buf, g) {
  return verifyBlocksDirect(parseStrictBytes(buf, U * g), g);
}

function serializeCanonical(blocks) {
  const canon = blocks
    .map((b) => [...b].sort((x, y) => x - y))
    .sort((a, b) => {
      for (let i = 0; i < K; i++) if (a[i] !== b[i]) return a[i] - b[i];
      return 0;
    });
  return Buffer.from(canon.map((b) => b.join(" ")).join("\n") + "\n", "ascii");
}

function runSelfTests(buf, blocks, g) {
  const v = U * g;
  let neg = 0;
  let pos = 0;
  const mustFailRaw = (name, b) => {
    try {
      verifyRaw(b, g);
    } catch {
      neg++;
      return;
    }
    throw new Error(`SELF-TEST FAILURE: accepted invalid raw case ${name}`);
  };
  const mustFailBlocks = (name, blks) => {
    try {
      verifyBlocksDirect(blks, g);
    } catch {
      neg++;
      return;
    }
    throw new Error(`SELF-TEST FAILURE: accepted invalid block case ${name}`);
  };

  const nl = buf.indexOf(0x0a);
  const nl2 = buf.indexOf(0x0a, nl + 1);
  const line0 = buf.subarray(0, nl);
  const line1 = buf.subarray(nl + 1, nl2);

  mustFailRaw("empty", Buffer.alloc(0));
  mustFailRaw("no_trailing_lf", buf.subarray(0, buf.length - 1));
  mustFailRaw("crlf", Buffer.concat([line0, Buffer.from("\r\n"), buf.subarray(nl + 1)]));
  mustFailRaw("trailing_blank", Buffer.concat([buf, Buffer.from("\n")]));
  mustFailRaw("leading_zero", Buffer.concat([Buffer.from("0"), buf]));
  mustFailRaw("unsorted_lines", Buffer.concat([line1, Buffer.from("\n"), line0, Buffer.from("\n"), buf.subarray(nl2 + 1)]));
  mustFailBlocks("missing_last", blocks.slice(0, -1));
  mustFailBlocks("extra_dup", [...blocks, blocks[0]]);
  mustFailBlocks("dup_replace", blocks.map((b, i) => (i === 5 ? blocks[0] : b)));

  // 5 team- and degree-preserving trades
  let tp = 0;
  for (let i = 0; i < blocks.length && tp < 5; i++) {
    const x = blocks[i][0];
    const tx = x % U;
    for (let j = i + 1; j < blocks.length; j++) {
      const py = blocks[j].findIndex((p) => p % U === tx && p !== x);
      if (py < 0) continue;
      const mut = blocks.map((b) => [...b]);
      [mut[i][0], mut[j][py]] = [mut[j][py], mut[i][0]];
      mut[i].sort((a, b) => a - b);
      mut[j].sort((a, b) => a - b);
      mustFailBlocks(`team_deg_trade_${tp}`, mut);
      tp++;
      break;
    }
  }

  // 5 teammate-creating degree-preserving trades
  let tm = 0;
  for (let i = 0; i < blocks.length && tm < 5; i++) {
    const x = blocks[i][0];
    const t1 = blocks[i][1] % U;
    for (let j = i + 1; j < blocks.length; j++) {
      const py = blocks[j].findIndex((p) => p % U === t1 && !blocks[i].includes(p) && !blocks[j].includes(x));
      if (py < 0) continue;
      const mut = blocks.map((b) => [...b]);
      [mut[i][0], mut[j][py]] = [mut[j][py], mut[i][0]];
      mut[i].sort((a, b) => a - b);
      mut[j].sort((a, b) => a - b);
      mustFailBlocks(`teammate_deg_trade_${tm}`, mut);
      tm++;
      break;
    }
  }

  // 3 valid relabellings (deterministic LCG)
  let seed = 20261219;
  const rand = () => {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed;
  };
  const shuffle = (arr) => {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = rand() % (i + 1);
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
  };
  for (let trial = 0; trial < 3; trial++) {
    const tperm = Array.from({ length: U }, (_, i) => i);
    shuffle(tperm);
    const pmap = new Int32Array(v);
    for (let t = 0; t < U; t++) {
      const mem = Array.from({ length: g }, (_, i) => i);
      shuffle(mem);
      for (let r = 0; r < g; r++) pmap[t + U * r] = tperm[t] + U * mem[r];
    }
    const relabeled = blocks.map((b) => b.map((p) => pmap[p]));
    verifyRaw(serializeCanonical(relabeled), g);
    pos++;
  }

  console.log(`SELF-TESTS PASSED: rejected=${neg} (6 format, 3 count/dup, ${tp} team+deg trades, ${tm} teammate+deg trades), accepted_relabellings=${pos}`);
}

const args = process.argv.slice(2);
if (args.length < 1) {
  console.error("Usage: node audit14.mjs <blocks_file> [g=14] [--self-test]");
  process.exit(2);
}
const filePath = args[0];
let g = 14;
let selfTest = false;
for (const a of args.slice(1)) {
  if (a === "--self-test") selfTest = true;
  else g = Number.parseInt(a, 10);
}

const buf = fs.readFileSync(filePath);
const digest = crypto.createHash("sha256").update(buf).digest("hex");
const blocks = parseStrictBytes(buf, U * g);
const stats = verifyBlocksDirect(blocks, g);
console.log(`PASS: 5-GDD of type ${g}^15`);
console.log(`  file: ${filePath}`);
console.log(`  bytes: ${buf.length}`);
console.log(`  sha256: ${digest}`);
console.log(`  points: ${stats.v} (15 teams of ${g} by mod 15)`);
console.log(`  blocks: ${stats.blocks} (degree ${stats.degree} at every point)`);
console.log(`  pairs: ${stats.totalPairs} total = ${stats.crossOnce} cross-team (each 1x) + ${stats.sameZero} within-team (each 0x)`);
if (selfTest) runSelfTests(buf, blocks, g);
