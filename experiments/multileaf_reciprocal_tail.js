// Compare direct bounded-morphism counts with all three reciprocal-model masses.
// n=5, r=3. The common denominator is 40^10 * 3^5.
const assert = require('node:assert/strict');
const n = 5, full = 31, cut = 6;
const params = [4n,9n,14n].map(b => ({b, s:18n-b, z:4n+b}));
function labelledMaps(rows) {
  const valid = [];
  for(let code=0;code<4**n;code++) {
    const labels = Array.from({length:n},(_,v)=>(code>>(2*v))&3);
    if(new Set(labels).size!==4) continue;
    const fibres = Array.from({length:4},(_,c)=>labels.reduce((mask,label,v)=>
      label===c ? mask|(1<<v) : mask,0));
    if(labels.every((label,v)=>fibres.every((f,c)=>
      Boolean(rows[v]&f)===(label===0 || c===0 || label===c)))) valid.push({labels,fibres});
  }
  return valid;
}
function masses(edges) {
  const closure = Array.from({length:n},(_,v)=>1<<v);
  for(const [a,b] of edges){ closure[a]|=1<<b; closure[b]|=1<<a; }
  const maps = labelledMaps(closure);
  const base = Array(n).fill(0);
  const total=params.map(()=>0n);
  function visit(i,mutual) {
    if(i===edges.length) {
      for(let loops=0;loops<=full;loops++) {
        const rows=base.map((row,v)=>row|(loops&(1<<v)));
        const x=maps.filter(({labels,fibres})=>labels.every((label,v)=>
          fibres.every((f,c)=>Boolean(rows[v]&f)===(label===0||c===0||label===c)))).length;
        if(x<cut) continue;
        const openLoops=BigInt(loops.toString(2).replace(/0/g,'').length);
        params.forEach(({b,s,z},j)=>{
          total[j]+=2n**openLoops * b**BigInt(mutual) *
            s**BigInt(edges.length-mutual) * z**BigInt(10-edges.length);
        });
      }
      return;
    }
    const [a,b]=edges[i];
    for(const mode of [1,2,3]){
      if(mode&1) base[a]|=1<<b;
      if(mode&2) base[b]|=1<<a;
      visit(i+1,mutual+Number(mode===3));
      base[a]&=~(1<<b); base[b]&=~(1<<a);
    }
  }
  visit(0,0);
  return total;
}
const spokes=[[0,1],[0,2],[0,3],[0,4]];
const cross=[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4]];
const D=masses(spokes), V=masses([...spokes,[1,2]]);
const U1=masses(cross), U2=masses([...cross,[0,1]]);
params.forEach(({b,s,z},j)=>{
  const A=(b+s)**2n-s*s, J=9n*b+12n*s, H=J+4n*z;
  assert.equal(D[j],32n*z**6n*(4n*b**3n*s+b**4n));
  assert.equal(U1[j]+U2[j],8n*A**3n*z**3n*H);
  assert.equal(V[j],8n*b*b*A*z**5n*J);
  assert.equal(A>18n*z,j===1);
});
console.log('Passed: three families at three exact reciprocal laws, n=5, r=3.');
