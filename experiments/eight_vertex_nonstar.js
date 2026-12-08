// All undirected graphs through seven vertices modulo relabelling, then every
// one-vertex extension. Bit i*(i-1)/2+j denotes the edge {i,j} for j<i.
const assert = require('node:assert/strict');
const edge = (i,j) => 1 << (Math.max(i,j)*(Math.max(i,j)-1)/2 + Math.min(i,j));
function representatives(n) {
  const seen = new Uint8Array(2**(n*(n-1)/2));
  const perms = [];
  function extend(p) {
    if (p.length === n) {
      const bits = [];
      for (let i=1;i<n;i++) for (let j=0;j<i;j++) bits.push(edge(p[i],p[j]));
      perms.push(bits);
    } else for (let i=0;i<n;i++) if (!p.includes(i)) extend([...p,i]);
  }
  extend([]);
  const reps = [];
  for (let g=0;g<seen.length;g++) if (!seen[g]) {
    reps.push(g);
    for (const perm of perms) {
      let mask=0;
      for (let bits=g;bits;bits &= bits-1) mask |= perm[31-Math.clz32(bits & -bits)];
      seen[mask]=1;
    }
  }
  return reps;
}
function count(rows) {
  const full=(1<<rows.length)-1;
  const hood=new Uint16Array(full+1);
  for (let a=1;a<=full;a++)
    hood[a]=hood[a & (a-1)] | rows[31-Math.clz32(a & -a)];
  let maps=0;
  for (let a=1;a<full;a++) {
    const b=full ^ hood[a], c=hood[a] ^ a;
    if (b && hood[c]===full && (hood[b]&c)===c) maps++;
  }
  return maps;
}
module.exports = {representatives, count, edge};
if (require.main === module) {
const reps=representatives(7);
assert.equal(reps.length,1044);
let best=0, types=new Set();
for (const g of reps) for (let extra=0;extra<128;extra++) {
  const rows=Array.from({length:8},(_,i)=>1<<i);
  const graph=g | (extra<<21);
  for (let i=1;i<8;i++) for (let j=0;j<i;j++) if (graph & edge(i,j)) {
    rows[i] |= 1<<j;
    rows[j] |= 1<<i;
  }
  const degrees=rows.map(r=>r.toString(2).replace(/0/g,'').length-1);
  if (degrees.includes(7) && degrees.filter(d=>d===1).length===7) continue;
  const maps=count(rows);
  if (maps>=best) {
    if (maps>best) {best=maps; types.clear();}
    // Test the actual adjacency matrix against the complete bipartite candidate.
    const matches=degrees.filter(d=>d===6).length===2 &&
      degrees.filter(d=>d===2).length===6 &&
      rows.every((r,i)=>rows.every((_,j)=>Boolean(r & (1<<j)) === (i===j || degrees[i]!==degrees[j])));
    types.add(matches?'K2,6':'other');
  }
}
console.log({extensions:reps.length*128,best,types:[...types]});
assert.equal(best,64);
assert.deepEqual([...types],['K2,6']);
}
