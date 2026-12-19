#!/usr/bin/env node
// Second independent definition-level checker for 5-GDD(g^15) in JavaScript.
// Reads canonical LF block list, verifies every C(15g, 2) pair in an explicit
// typed array without using symmetry, and verifies SHA-256.

import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const filePath = process.argv[2] || path.join(here, "blocks_58_15.txt");
const g = Number(process.argv[3] || 58);
const u = 15;
const k = 5;
const v = u * g;

const raw = fs.readFileSync(filePath);
const sha256 = crypto.createHash("sha256").update(raw).digest("hex");

if (raw.includes(13)) throw new Error("CR byte found; expected LF only");
if (raw.length === 0 || raw[raw.length - 1] !== 10) {
  throw new Error("File must end with LF");
}

const lines = raw.toString("ascii").split("\n").slice(0, -1);
const expectedCross = (u * (u - 1) * g * g) / 2;
const expectedTeammate = (u * g * (g - 1)) / 2;
const expectedBlocks = expectedCross / 10;
const expectedDegree = ((u - 1) * g) / 4;

if (lines.length !== expectedBlocks) {
  throw new Error(`Expected ${expectedBlocks} lines, got ${lines.length}`);
}

const pairCounts = new Uint16Array(v * v);
const deg = new Uint32Array(v);
let prev = null;

for (let li = 0; li < lines.length; li++) {
  const line = lines[li];
  const parts = line.split(" ");
  if (parts.length !== k) throw new Error(`Line ${li + 1}: wrong token count`);
  const pts = new Int32Array(k);
  let teamMask = 0;
  for (let i = 0; i < k; i++) {
    const tok = parts[i];
    if (!/^(0|[1-9][0-9]*)$/.test(tok)) {
      throw new Error(`Line ${li + 1}: non-canonical token ${tok}`);
    }
    const x = Number(tok);
    if (x < 0 || x >= v) throw new Error(`Line ${li + 1}: point ${x} out of range`);
    if (i > 0 && x <= pts[i - 1]) {
      throw new Error(`Line ${li + 1}: not strictly increasing`);
    }
    pts[i] = x;
    const tbit = 1 << (x % u);
    if (teamMask & tbit) throw new Error(`Line ${li + 1}: duplicate team`);
    teamMask |= tbit;
  }
  if (prev !== null) {
    let cmp = 0;
    for (let i = 0; i < k; i++) {
      if (pts[i] !== prev[i]) {
        cmp = pts[i] - prev[i];
        break;
      }
    }
    if (cmp <= 0) throw new Error(`Line ${li + 1}: lines not strictly sorted`);
  }
  prev = pts;

  for (let i = 0; i < k; i++) {
    const a = pts[i];
    deg[a]++;
    for (let j = i + 1; j < k; j++) {
      const b = pts[j];
      pairCounts[a * v + b]++;
      pairCounts[b * v + a]++;
    }
  }
}

for (let x = 0; x < v; x++) {
  if (deg[x] !== expectedDegree) {
    throw new Error(`Point ${x}: degree ${deg[x]} != ${expectedDegree}`);
  }
}

let crossOnce = 0;
let teammateZero = 0;
for (let a = 0; a < v; a++) {
  const ta = a % u;
  const row = a * v;
  for (let b = a + 1; b < v; b++) {
    const c = pairCounts[row + b];
    if (ta === b % u) {
      if (c !== 0) throw new Error(`Teammate pair (${a},${b}) appeared ${c} times`);
      teammateZero++;
    } else {
      if (c !== 1) throw new Error(`Cross pair (${a},${b}) appeared ${c} times`);
      crossOnce++;
    }
  }
}

if (crossOnce !== expectedCross || teammateZero !== expectedTeammate) {
  throw new Error(`Pair total mismatch: cross=${crossOnce}, teammate=${teammateZero}`);
}

console.log(
  `JS PASS ${filePath}: bytes=${raw.length} sha256=${sha256} blocks=${lines.length} ` +
    `deg=${expectedDegree} cross_once=${crossOnce} teammate_zero=${teammateZero}`
);
