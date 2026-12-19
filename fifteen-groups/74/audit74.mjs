// Second, separate implementation of the definition-level check (JavaScript).
// Written from the definition only: points 0..15g-1, team of p is p mod 15, blocks of five
// points from five teams, every cross-team pair in exactly one block, no teammate pair in any.
// All C(15g,2) pairs are read from an explicit table. No symmetry is used.
// Usage: node audit74.mjs FILE [g]
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

const file = process.argv[2];
const g = Number(process.argv[3] ?? 74);
const T = 15, n = T * g;
const fail = (m) => { console.log('FAIL: ' + m); process.exit(1); };

const buf = readFileSync(file);
console.log('bytes  : ' + buf.length);
console.log('sha256 : ' + createHash('sha256').update(buf).digest('hex'));
if (buf.length === 0 || buf[buf.length - 1] !== 10) fail('file must end with LF');
for (let i = 0; i < buf.length; i++) {
  const c = buf[i];
  if (!((c >= 48 && c <= 57) || c === 32 || c === 10)) fail('illegal byte at offset ' + i);
}
const lines = buf.toString('latin1').slice(0, -1).split('\n');
if (lines.length !== 21 * g * g / 2) fail('block count ' + lines.length);

const count = new Uint8Array(n * n);      // count[a*n+b] for a < b
const degree = new Int32Array(n);
let prev = null;
for (let li = 0; li < lines.length; li++) {
  const parts = lines[li].split(' ');
  if (parts.length !== 5) fail('line ' + (li + 1) + ' does not have five fields');
  const b = parts.map((s) => {
    if (!/^(0|[1-9][0-9]{0,8})$/.test(s)) fail('line ' + (li + 1) + ' bad number');
    return Number(s);
  });
  const teams = new Set();
  for (let i = 0; i < 5; i++) {
    if (b[i] >= n) fail('line ' + (li + 1) + ' point out of range');
    if (i > 0 && !(b[i - 1] < b[i])) fail('line ' + (li + 1) + ' not increasing');
    teams.add(b[i] % T);
  }
  if (teams.size !== 5) fail('line ' + (li + 1) + ' has teammates');
  if (prev !== null) {
    let cmp = 0;
    for (let i = 0; i < 5 && cmp === 0; i++) cmp = prev[i] - b[i];
    if (!(cmp < 0)) fail('line ' + (li + 1) + ' out of order or repeated');
  }
  prev = b;
  for (let i = 0; i < 5; i++) {
    degree[b[i]]++;
    for (let j = i + 1; j < 5; j++) {
      const k = b[i] * n + b[j];
      if (count[k] === 255) fail('pair overflow');
      count[k]++;
    }
  }
}
for (let p = 0; p < n; p++) if (degree[p] !== 7 * g / 2) fail('degree of ' + p + ' is ' + degree[p]);
let cross = 0, same = 0, pairs = 0;
for (let a = 0; a < n; a++) {
  for (let b = a + 1; b < n; b++) {
    pairs++;
    const c = count[a * n + b];
    if (a % T === b % T) { if (c !== 0) fail('teammates ' + a + ',' + b + ' meet'); same++; }
    else { if (c !== 1) fail('pair ' + a + ',' + b + ' covered ' + c + ' times'); cross++; }
  }
}
if (pairs !== n * (n - 1) / 2 || cross !== 105 * g * g || same !== T * g * (g - 1) / 2) fail('totals');
console.log(`blocks ${lines.length}, degree ${7 * g / 2}, pairs ${pairs}, cross once ${cross}, teammate absent ${same}`);
console.log(`PASS: 5-GDD of type ${g}^15, index one`);
