// Node 22. Check the disk file directly, then rebuild via generator closure.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const bytes = readFileSync(new URL('blocks_14_15.txt', import.meta.url));
const compare = (a,b) => {
  for(let i=0; i<5; ++i) if(a[i]!==b[i]) return a[i]-b[i];
  return 0;
};
const encode = rows => Buffer.from(rows.map(row => row.join(' ')+'\n').join(''));

function verify(data) {
  const lines=data.toString('latin1').split('\n');
  assert.equal(lines.pop(),'');
  assert.equal(lines.length,2058);
  const rows=lines.map(line => line.split(' ').map(Number));
  assert.ok(data.equals(encode(rows)));
  const degree = Array(210).fill(0);
  const pairs = Array(44100).fill(0);
  for(const [n,row] of rows.entries()) {
    assert.equal(row.length,5);
    if(n) assert.ok(compare(rows[n-1],row)<0);
    for(let j=0;j<5;j++) {
      const x=row[j];
      assert.ok(Number.isInteger(x) && x>=0 && x<210);
      degree[x]++;
      for(let k=0;k<j;k++) {
        const y=row[k];
        assert.ok(y<x && y%15!==x%15);
        pairs[210*y+x]++;
      }
    }
  }
  let cross=0, same=0;
  for(let i=0;i<210;i++) {
    assert.equal(degree[i],49);
    for(let j=i+1;j<210;j++){
      const want=Number(i%15!==j%15);
      assert.equal(pairs[210*i+j],want,'pair coverage');
      if(want) cross++; else same++;
    }
  }
  assert.equal(cross,20580);
  assert.equal(same,1365);
  return rows;
}
const rows=verify(bytes);
const broken=rows.map(row=>row.slice());
const i=broken.findIndex(row=>row.includes(15));
broken[0][0]=15;
broken[i][broken[i].indexOf(15)]=0;
broken.forEach(r=>r.sort((a,b)=>a-b));
assert.throws(()=>verify(encode(broken.sort(compare))),/pair coverage/);

// Read the printed representatives and starters as data.
const proof=readFileSync(new URL('PROOF14.md',import.meta.url),'utf8');
const reps=proof.split('~~~text')[1].split('~~~')[0].trim().split(/\s+/);
assert.equal(reps.length,30);
const seeds=[...proof.matchAll(/^\| (0(?: \d+){4}) \| (\d+) \| (\d+) \|/gm)];
assert.equal(seeds.length,8);
const canonical=s=>s[0]<s[1]?s:s[1]+s[0]+s[3]+s[2]+s[4];
const mates=reps.map(s=>reps.indexOf(canonical(s.slice(2,4)+s.slice(0,2)+s[4])));
const teams=mates.map((j,i)=>Math.min(i,j));
const order=[...new Set(teams)];
const file=x=>{
  const i=Math.floor(x/7);
  return order.indexOf(teams[i])+15*(x%7)+105*Number(i>mates[i]);
};
const maps=['12034','12340'].map(a=>reps.map(p=>{
  const j=reps.indexOf(canonical([...p].map(x=>a[x]).join('')));
  assert.ok(j>=0);
  return j;
}));
const gens=[x=>x%7===6?x-6:x+1,...maps.map(m=>x=>7*m[Math.floor(x/7)]+x%7)];
const result=[];
for(const [,line,count,degree] of seeds){
  const todo=[line.split(' ').map(Number)], seen=new Set();
  let atZero=0;
  while(todo.length){
    const r=todo.pop().sort((a,b)=>a-b);
    if(seen.has(r.join())) continue;
    seen.add(r.join());
    if(r.includes(0)) atZero++;
    result.push(r.map(file).sort((a,b)=>a-b));
    for(const g of gens) todo.push(r.map(g));
  }
  assert.equal(seen.size,+count);
  assert.equal(atZero,+degree);
}
assert.ok(encode(result.sort(compare)).equals(bytes));
console.log('All 21945 pairs, degrees, swap test and generator closure passed.',
            createHash('sha256').update(bytes).digest('hex'));
