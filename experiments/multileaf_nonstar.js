// Exhaustive on undirected graph types; the proof reduces directed sources by closure.
const assert = require('node:assert/strict');
const { representatives, edge } = require('./eight_vertex_nonstar');

function onto(points, colours) {
  let counts = [1, ...Array(colours).fill(0)];
  for (let i = 0; i < points; i++) {
    counts = counts.map((value, j) => j * (value + (counts[j-1] || 0)));
  }
  return counts[colours];
}

function assignments(n, r) {
  const result = [], fibres = Array(r+1).fill(0), labels = [];
  function extend(v) {
    if (v === n) {
      if (fibres.every(Boolean)) result.push({labels: [...labels], fibres: [...fibres]});
      return;
    }
    for (let label = 0; label <= r; label++) {
      labels.push(label);
      fibres[label] |= 1 << v;
      extend(v+1);
      fibres[label] ^= 1 << v;
      labels.pop();
    }
  }
  extend(0);
  return result;
}

function count(rows, maps) {
  let total = 0;
  for (const {labels, fibres} of maps) {
    const valid = rows.every((row, v) => {
      const label = labels[v];
      if (!label) return fibres.every(fibre => (row & fibre) !== 0);
      const allowed = fibres[0] | fibres[label];
      return (row & ~allowed) === 0 && (row & fibres[0]) !== 0 && (row & fibres[label]) !== 0;
    });
    if (valid) total++;
  }
  return total;
}

for (const n of [5,6,7]) {
  const types = representatives(n);
  for (let r = 3; r <= n-2; r++) {
    const maps = assignments(n,r), full = (1<<n)-1;
    const boundary = onto(n-2,r);
    let maximum = 0, ties = 0;
    for (const g of types) {
      const rows = Array.from({length:n}, (_,v) => 1<<v);
      for (let i=1; i<n; i++) for (let j=0; j<i; j++) if (g & edge(i,j)) {
        rows[i] |= 1<<j;
        rows[j] |= 1<<i;
      }
      const hub = rows.indexOf(full);
      if (hub>=0 && rows.every((row,v)=>v===hub || row===((1<<hub)|(1<<v)))) continue;
      const value = count(rows,maps);
      maximum = Math.max(maximum,value);
      if (value===boundary) ties++;
    }
    assert.equal(maximum,boundary);
    const star = [full, ...Array.from({length:n-1},(_,i)=>1|(1<<(i+1)))];
    for (let d=n-1; d>=0; d--) {
      assert.equal(count(star,maps),onto(d,r)*r**(n-1-d));
      if (d) star[0] ^= 1<<d;
    }
    star[0]=full;
    star[1] |= 1<<2;
    assert.equal(count(star,maps),boundary);
    const bip = Array.from({length:n},(_,i)=>(1<<i)|(i<2 ? full^3 : 3));
    assert.equal(count(bip,maps),boundary);
    console.log({n,r,types:types.length,maximum,undirectedTies:ties});
  }
}

// Exact probability check for one labelled copy of each boundary closure at p=1/3.
// Multiply every probability by 3^25. Every absent arrow has weight two.
const nSmall=5, boundaryMaps=assignments(nSmall,3);
function closureWeight(edges) {
  const base=Array(nSmall).fill(0);
  let mass=0n;
  function orient(index) {
    if (index===edges.length) {
      for (let loops=0;loops<1<<nSmall;loops++) {
        const rows=base.map((row,v)=>row|(loops&(1<<v)));
        if (count(rows,boundaryMaps)!==6) continue;
        const arrows=rows.reduce((sum,row)=>sum+row.toString(2).replace(/0/g,'').length,0);
        mass+=2n**BigInt(25-arrows);
      }
      return;
    }
    const [u,v]=edges[index];
    for (const direction of [1,2,3]) {
      if (direction&1) base[u]|=1<<v;
      if (direction&2) base[v]|=1<<u;
      orient(index+1);
      base[u]&=~(1<<v);
      base[v]&=~(1<<u);
    }
  }
  orient(0);
  return mass;
}
const cross=[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4]];
assert.equal(closureWeight(cross)+closureWeight([...cross,[0,1]]),2n**6n*5n**5n);
assert.equal(closureWeight([[0,1],[0,2],[0,3],[0,4],[1,2]]),2n**10n*5n*21n);
console.log('Directed boundary weights verified at n=5, r=3, p=1/3.');
