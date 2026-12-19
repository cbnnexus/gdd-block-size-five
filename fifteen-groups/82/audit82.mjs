/* Standalone definition-level audit. Node 20+ with no packages. */
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { strict as assert } from 'node:assert';

const n = 15*82, count = 70602;
const compare = (a,b) => {
  for (let i=0; i<5; ++i) if (a[i]!==b[i]) return a[i]-b[i];
  return 0;
};
function check(bytes) {
  const lines = bytes.toString('latin1').split('\n');
  if (lines.pop()!=='' || lines.length!==count) throw Error('length');
  const degree = new Uint32Array(n);
  const pairs = new Uint32Array(n*n);
  let last;
  const blocks = lines.map(line => {
    if (!/^[0-9]{1,4}( [0-9]{1,4}){4}$/.test(line)) throw Error('format');
    const row = line.split(' ').map(Number);
    if (row.join(' ')!==line) throw Error('encoding');
    if (last && compare(last,row)>=0) throw Error('block order or duplicate');
    last = row;
    const teams = new Set();
    for (let i=0; i<5; ++i) {
      const x = row[i];
      if (x>=n || (i && x<=row[i-1])) throw Error('point');
      teams.add(x%15);
      degree[x]++;
      for (let j=0; j<i; ++j) pairs[row[j]*n+x]++;
    }
    if (teams.size!==5) throw Error('teams');
    return row;
  });
  if (degree.some(d => d!==287)) throw Error('degree');
  let across=0, within=0;
  for (let i=0; i<n; ++i) for (let j=i+1; j<n; ++j) {
    const same = (j-i)%15===0;
    if (pairs[i*n+j]!==Number(!same)) throw Error('pair');
    if (same) ++within; else ++across;
  }
  assert.equal(across,706020);
  assert.equal(within,49815);
  return blocks;
}
const bytes = readFileSync(process.argv[2] ?? new URL('blocks_82_15.txt',import.meta.url));
const rows = check(bytes);
console.log(rows.length, 'distinct blocks, degree 287, all 755835 pairs OK',
            createHash('sha256').update(bytes).digest('hex'));
const raw = bytes.toString('latin1'), first = raw.split('\n',1)[0];
let bad = 0;
function reject(s, match=Error) {
  assert.throws(()=>check(Buffer.from(s,'latin1')),match);
  ++bad;
}
reject(raw.slice(0,-1));
reject(raw.slice(first.length+1));
reject(raw+'\n');
reject(raw.replace(first,raw.split('\n',2)[1]));
for (const s of ['','1 2 3 4','1 2 3 4 5 6','0 0 1 2 3','0 1 2 3 1230',
     '0 1 2 3 15','0 2 1 3 4','-1 1 2 3 4','0 1 2 3 04','0  1 2 3 4',
     '0 1 2 3 4\r','0 1 2 3 4\x80','0 1 2 3 4.0']) reject(raw.replace(first,s));
const canonical = blocks => blocks.sort(compare).map(b=>b.join(' ')+'\n').join('');
const sorted = a => a.sort((x,y)=>x-y);
for (let team=0; team<15; ++team) {
  // Exchange two players from one team in exactly one block apiece.
  // Preserve every player's degree and every block's team composition.
  const i = rows.findIndex(r=>r.includes(team));
  const j = rows.findLastIndex(r=>r.includes(team+15));
  const changed = rows.slice();
  for (const k of [i,j])
    changed[k]=sorted(rows[k].map(x=>x%15===team ? (k===i ? team+15 : team) : x));
  reject(canonical(changed),/^Error: pair$/);
}
const valid = canonical(rows.map(r=>sorted(r.map(x=>(n-1-x)))));
check(Buffer.from(valid));
console.log(bad,'damaged schedules refused, valid relabelling accepted');
