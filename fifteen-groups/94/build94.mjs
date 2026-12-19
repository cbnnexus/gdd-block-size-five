// A 5-GDD of type 94^15 built from the 5-GDD of type 18^15 (Forbes 2023, Lemma 2.2, w = 15).
//
// Master design: TD(5,19) over Z_19 with its five groups added as blocks of size 19; delete the
// point (0,0).  That leaves a {5,19}-GDD of type 4^19 18^1 on 94 points.
// Give every point 15 copies (p, j), j in Z_15.  On each master block of size k put a 5-MGDD of type
// 15^k (groups {p} x Z_15, holes block x {j}); on each master group of size 4 or 18 put a 5-GDD of
// type 4^15 or 18^15 with groups (master group) x {j}.  The result has groups (all points) x {j}:
// fifteen groups of 94.
//
// Ingredients, all explicit: a (15,5,1) difference matrix over Z_15 (5-MGDD 15^5), nine base blocks
// under a group of order 399 (5-MGDD 15^19), a (61,5,1) cyclic difference family (5-GDD 4^15 by
// deleting a point), and gdd_18_15.json.
//
//   node build94.mjs          build blocks_94_15.txt from ingredients.json and check every pair
import { readFileSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const mod = (a, n) => ((a % n) + n) % n

function developBlocks(baseBlocks, gens) {
  const seen = new Map()
  for (const base of baseBlocks) {
    const stack = [[...base].sort((x, y) => x - y)]
    seen.set(stack[0].join(','), stack[0])
    while (stack.length) {
      const b = stack.pop()
      for (const g of gens) {
        const c = b.map((x) => g[x]).sort((x, y) => x - y)
        const key = c.join(',')
        if (!seen.has(key)) { seen.set(key, c); stack.push(c) }
      }
    }
  }
  return [...seen.values()]
}

// ---------------------------------------------------------------- the three searched ingredients
// 5-MGDD of type 15^19: points (x, y) = x*15 + y, x in Z_19 (19 groups of 15), y in Z_15 (15 holes of 19)
const M19 = 285
// Two copies of Z_7 and a fixed team 14.
const hole1 = (y) => (y === 14 ? 14 : y < 7 ? (y + 1) % 7 : 7 + ((y - 7 + 1) % 7))
const m19gens = [
  Array.from({ length: M19 }, (_, p) => mod(Math.floor(p / 15) + 1, 19) * 15 + (p % 15)),
  Array.from({ length: M19 }, (_, p) => mod(Math.floor(p / 15) * 7, 19) * 15 + (p % 15)),
  Array.from({ length: M19 }, (_, p) => Math.floor(p / 15) * 15 + hole1(p % 15)),
]
// BIBD(61,5,1): points Z_61 under x -> x+1
const b61gens = [Array.from({ length: 61 }, (_, p) => (p + 1) % 61)]

function isDM(D) {
  if (D.length !== 5 || D.some((r) => r.length !== 15)) return false
  for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) {
    if (new Set(D[a].map((x, c) => mod(D[b][c] - x, 15))).size !== 15) return false
  }
  return true
}
// ---------------------------------------------------------------- assembly
function build() {
  const ing = JSON.parse(readFileSync(join(here, 'ingredients.json'), 'utf8'))
  if (ing.dm15.some(r => r[0] !== 0) || !isDM(ing.dm15)) throw new Error('difference matrix invalid')
  // 5-MGDD 15^5 as blocks of (position s, y)
  const mgdd5 = []
  for (let c = 1; c < 15; c++) for (let t = 0; t < 15; t++) mgdd5.push(ing.dm15.map((row) => mod(row[c] + t, 15)))
  // 5-MGDD 15^19 as blocks of points x*15+y
  const mgdd19 = developBlocks(ing.mgdd19, m19gens)
  if (mgdd19.length !== 3591) throw new Error('MGDD 15^19 has ' + mgdd19.length + ' blocks')
  // 5-GDD 4^15 from BIBD(61,5,1) minus the point 0
  const bibd = developBlocks(ing.bibd61, b61gens)
  if (bibd.length !== 183) throw new Error('BIBD has ' + bibd.length + ' blocks')
  const g4groups = bibd.filter((b) => b.includes(0)).map((b) => b.filter((x) => x !== 0))
  const where4 = new Map()
  g4groups.forEach((grp, j) => grp.forEach((x, m) => where4.set(x, [j, m])))
  const gdd4 = bibd.filter((b) => !b.includes(0)).map((b) => b.map((x) => where4.get(x)))     // [group j, position m]
  if (g4groups.length !== 15 || gdd4.length !== 168) throw new Error('4^15 counts')
  // 5-GDD 18^15: ours; point x of Z_270 -> [group x mod 15, position floor(x/15)]
  const r18 = JSON.parse(readFileSync(join(here, 'gdd_18_15.json'), 'utf8'))
  const gdd18 = []
  for (const [bases, len] of [[r18.base_blocks, 135], [r18.short_blocks, 27]]) {
    for (const b of bases) for (let j = 0; j < len; j++) gdd18.push(b.map((x) => { const z = mod(x + 2 * j, 270); return [z % 15, Math.floor(z / 15)] }))
  }
  if (gdd18.length !== 3402) throw new Error('18^15 counts')

  // master {5,19}-GDD of type 4^19 18^1: TD(5,19) points (i, v), i < 5, v in Z_19, without (0,0)
  const idx = new Map()
  for (let i = 0; i < 5; i++) for (let v = 0; v < 19; v++) if (i || v) idx.set(i * 19 + v, idx.size)
  const mp = (i, v) => idx.get(i * 19 + mod(v, 19))
  const groups4 = [], blocks5 = [], blocks19 = []
  for (let a = 0; a < 19; a++) groups4.push([1, 2, 3, 4].map((i) => mp(i, a * i)))
  const group18 = Array.from({ length: 18 }, (_, k) => mp(0, k + 1))
  for (let a = 0; a < 19; a++) for (let b = 1; b < 19; b++) blocks5.push([0, 1, 2, 3, 4].map((i) => mp(i, a * i + b)))
  for (let i = 1; i < 5; i++) blocks19.push(Array.from({ length: 19 }, (_, v) => mp(i, v)))

  const pt = (p, j) => p * 15 + j          // final point; its group is j = (point mod 15)
  const blocks = []
  for (const B of blocks5) for (const blk of mgdd5) blocks.push(blk.map((y, s) => pt(B[s], y)))
  for (const B of blocks19) for (const blk of mgdd19) blocks.push(blk.map((p) => pt(B[Math.floor(p / 15)], p % 15)))
  for (const G of groups4) for (const blk of gdd4) blocks.push(blk.map(([j, m]) => pt(G[m], j)))
  for (const blk of gdd18) blocks.push(blk.map(([j, m]) => pt(group18[m], j)))
  for (const b of blocks) b.sort((x, y) => x - y)
  blocks.sort((x, y) => { for (let i = 0; i < 5; i++) if (x[i] !== y[i]) return x[i] - y[i]; return 0 })
  const text = blocks.map((b) => b.join(' ')).join('\n') + '\n'
  writeFileSync(join(here, 'blocks_94_15.txt'), text)
  console.log(`parts: ${blocks5.length}x${mgdd5.length} + ${blocks19.length}x${mgdd19.length} + ${groups4.length}x${gdd4.length} + ${gdd18.length} = ${blocks.length} blocks`)
  console.log('SHA-256', createHash('sha256').update(text).digest('hex'))

  // check every pair
  const g = 94, v = 15 * g
  const pair = new Uint8Array(v * v)
  const degree = new Uint32Array(v)
  let bad = blocks.length !== (21 * g * g) / 2 ? 1 : 0
  for (const b of blocks) {
    if (new Set(b).size !== 5 || new Set(b.map((x) => x % 15)).size !== 5) bad++
    for (let i = 0; i < 5; i++) { degree[b[i]]++; for (let j = i + 1; j < 5; j++) pair[b[i] * v + b[j]]++ }
  }
  let cross = 0, same = 0
  for (let x = 0; x < v; x++) {
    if (degree[x] !== (7 * g) / 2) bad++
    for (let y = x + 1; y < v; y++) {
      const c = pair[x * v + y]
      if (x % 15 === y % 15) { if (c !== 0) bad++; else same++ } else { if (c !== 1) bad++; else cross++ }
    }
  }
  console.log(bad === 0 && cross === 105 * g * g ? 'PASS' : 'FAIL', `blocks ${blocks.length}, cross pairs once ${cross} of ${105 * g * g}, teammate pairs absent ${same}, problems ${bad}`)
  if (bad || cross !== 927780 || same !== 65565) throw new Error('invalid design')
}

build()
