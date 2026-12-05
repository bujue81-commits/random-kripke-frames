// Exact threshold comparison for the fixed law p=9/20, b=1/10, loop rate 1/2.
const assert = require('node:assert/strict');

function onto(d,r) {
  let choose=1n, count=0n;
  for (let j=0;j<=r;j++) {
    const term=choose*BigInt(r-j)**BigInt(d);
    count+=j%2 ? -term : term;
    if(j<r) choose=choose*BigInt(r-j)/BigInt(j+1);
  }
  return count;
}

function cutoff(n,r) {
  const threshold=onto(n-2,r);
  const enough=d=>BigInt(r)**BigInt(n-1-d)*onto(d,r)>=threshold;
  let lo=r-1,hi=n-1;
  while(hi-lo>1) {
    const mid=Math.floor((hi+lo)/2);
    if(enough(mid)) hi=mid;
    else lo=mid;
  }
  assert.ok(!enough(hi-1) && enough(hi));
  return hi;
}

function compare(n,r) {
  const m=n-1,d=cutoff(n,r);
  // Sum the binomial tail with denominator 9^m, starting at the upper endpoint.
  let term=2n**BigInt(m),sum=term;
  for(let j=m;j>d;j--) {
    const numerator=term*BigInt(j)*7n;
    const denominator=2n*BigInt(m-j+1);
    assert.equal(numerator%denominator,0n);
    term=numerator/denominator;
    sum+=term;
  }
  const dual=20n*BigInt(m)*8n**BigInt(m-1);
  const special=144n*BigInt(m)*BigInt(m-1)*2n**BigInt(m-2);
  if(n===300) assert.ok(dual>sum ? dual>sum+special : sum>dual+special);
  return {n,r,d,compared:dual>sum?'U>D':dual<sum?'U<D':'U=D'};
}
for(const r of [8,32,96]) for(const theta of [0.4,0.5]) {
  console.log(compare(Math.round(r*Math.log(r)/theta),r));
}
assert.equal(cutoff(8,3),4);
const sameOrder=[compare(300,3),compare(300,60)];
assert.deepEqual(sameOrder.map(row=>row.compared),['U<D','U>D']);
console.log(sameOrder);
