// Second independent implementation of the pair check, in another language.
// Reads only the block list (no recipe, no symmetry) and counts every pair.
//   node audit26.mjs [blocks_26_15.txt] [g]
import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'

const path = process.argv[2] ?? 'blocks_26_15.txt'
const g = Number(process.argv[3] ?? 26)
const v = 15 * g
const bytes = readFileSync(path)
const text = bytes.toString('latin1')
const fail = (m) => { console.log('FAIL: ' + m); process.exit(1) }

if (!text.endsWith('\n') || text.includes('\r')) fail('line ends')
const lines = text.slice(0, -1).split('\n')
if (lines.length !== (21 * g * g) / 2) fail(`block count ${lines.length}`)
const pair = new Uint8Array(v * v)
const degree = new Uint32Array(v)
const seen = new Set()
for (const line of lines) {
  if (!/^(0|[1-9][0-9]*)( (0|[1-9][0-9]*)){4}$/.test(line)) fail('malformed line: ' + line)
  const b = line.split(' ').map(Number)
  for (const x of b) if (!(x >= 0 && x < v)) fail('point out of range: ' + line)
  if (new Set(b).size !== 5) fail('repeated point: ' + line)
  if (new Set(b.map((x) => x % 15)).size !== 5) fail('two teammates: ' + line)
  const key = [...b].sort((p, q) => p - q).join(',')
  if (seen.has(key)) fail('repeated block: ' + line)
  seen.add(key)
  for (let i = 0; i < 5; i++) {
    degree[b[i]]++
    for (let j = 0; j < 5; j++) if (i !== j) pair[b[i] * v + b[j]]++
  }
}
for (let x = 0; x < v; x++) if (degree[x] !== (7 * g) / 2) fail(`point ${x} lies in ${degree[x]} blocks`)
let examined = 0, cross = 0, same = 0
for (let x = 0; x < v; x++) {
  for (let y = x + 1; y < v; y++) {
    examined++
    const c = pair[x * v + y]
    if (c !== pair[y * v + x]) fail('asymmetric table')
    if (x % 15 === y % 15) { if (c !== 0) fail(`teammates ${x},${y} meet`); same++ }
    else { if (c !== 1) fail(`pair ${x},${y} met ${c} times`); cross++ }
  }
}
if (examined !== (v * (v - 1)) / 2 || cross !== 105 * g * g || same !== (15 * g * (g - 1)) / 2) fail('totals')
console.log(`PASS ${path}: ${lines.length} blocks, ${(7 * g) / 2} per point, ${cross} cross pairs once, ${same} teammate pairs absent, ${examined} pairs examined, SHA-256 ${createHash('sha256').update(bytes).digest('hex')}`)
