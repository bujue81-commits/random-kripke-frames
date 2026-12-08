// R counts ordered mutually determined peripheral fibres; empty fibres allowed.
const assert = require('node:assert/strict');
function relaxed(rows) {
  const full=(1<<rows.length)-1, hood=new Uint32Array(full+1);
  for(let a=1;a<=full;a++) hood[a]=hood[a&(a-1)] | rows[31-Math.clz32(a&-a)];
  let total=0;
  for(let a=0;a<=full;a++) if((full^hood[full^hood[a]])===a) total++;
  return total;
}
const cores=[ [[]] ];
for(let n=1;n<=19;n++) {
  const keep=[];
  function test(rows) {
    if(relaxed(rows)*4>2**n) keep.push(rows);
  }
  const path=Array.from({length:n},(_,i)=>(1<<i)|(i?1<<(i-1):0)|(i+1<n?1<<(i+1):0));
  test(path);
  if(n>=3) {
    const cycle=path.slice(); cycle[0]|=1<<(n-1);cycle[n-1]|=1;test(cycle);
  }
  const seen=new Set();
  // Generate degree-three extensions; extra isolates must all join the new vertex.
  for(let isolates=0;isolates<=3;isolates++) {
    const m=n-1-isolates;
    if(m<0 || m===1) continue; // a single isolated vertex is included in 'isolates'
    for(const core of cores[m]) {
      for(let mask=0;mask<(1<<m);mask++) {
        if(mask.toString(2).replace(/0/g,'').length!==3-isolates || (m && !mask)) continue;
        if(core.some((row,i)=>(mask&(1<<i)) && row.toString(2).replace(/0/g,'').length>=4)) continue;
        const rows=core.map((row,i)=>row | ((mask>>i & 1)<<(n-1)));
        let neighbours=mask;
        for(let i=m;i<n-1;i++) { rows.push((1<<i)|(1<<(n-1))); neighbours|=1<<i; }
        rows.push(neighbours|(1<<(n-1)));
        // Labelled deduplication only; retaining isomorphic copies is harmless.
        const key=rows.join(',');
        if(!seen.has(key)) {seen.add(key);test(rows);}
      }
    }
  }
  cores[n]=keep;
  console.log(n,keep.length);
  if(n>=8) assert.equal(keep.length,0);
}
