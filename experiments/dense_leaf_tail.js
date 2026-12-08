const assert = require('node:assert/strict');

// row[a] holds S(k + a, k) after the kth pass. The r! in N cancels.
function deletionBudget(r, h) {
  const labels = BigInt(r);
  const row = Array(h + 1).fill(0n);
  row[0] = 1n;
  for (let k = 1; k <= r; k++) {
    const colors = BigInt(k);
    for (let a = 1; a <= h; a++) {
      row[a] += colors * row[a - 1];
    }
  }

  const threshold = row[h - 1];
  let scale = 1n;
  for (let deleted = 1; deleted <= h; deleted++) {
    scale *= labels;
    if (scale * row[h - deleted] < threshold) return deleted - 1;
  }
  return h;
}

function countSurjections(points, colors) {
  let count = 0n;
  let choose = 1n;
  for (let i = 0; i <= colors; i++) {
    const term = choose * BigInt(colors - i) ** BigInt(points);
    count += i % 2 === 0 ? term : -term;
    choose = choose * BigInt(colors - i) / BigInt(i + 1);
  }
  return count;
}

for (let r = 3; r <= 18; r++) {
  for (let h = 1; h <= 12; h++) {
    const m = r + h;
    const threshold = countSurjections(m - 1, r);
    let best = 0;
    for (let deleted = 1; deleted <= h; deleted++) {
      const count = BigInt(r) ** BigInt(deleted) * countSurjections(m - deleted, r);
      if (count >= threshold) best = deleted;
    }
    assert.equal(deletionBudget(r, h), best);
  }
}
console.log('192 budgets agree with inclusion-exclusion.');

for (const q of [8, 16, 32, 50, 64]) {
  assert.equal(deletionBudget(q * q, q / 2 + 1), 2);
  assert.ok(deletionBudget(q * q, q / 2 + 2) >= 3);
}
console.log('Checked both sides of the critical window for five square label counts.');

// b=1/10, s=1/5, z=1/2, loop probability=1/2.
// D, U, V have a common rescaling by which their masses are integers.
const r = 256;
for (const h of [1, 2, 6, 9, 10, 12, 32]) {
  const m = BigInt(r + h);
  const budget = deletionBudget(r, h);
  let sum = 1n;
  let term = 1n;
  for (let i = 1n; i <= BigInt(budget); i++) {
    term = term * (m - i + 1n) * 2n / i;
    sum += term;
  }
  const star = 2n * sum;
  const doubleCenter = 17n * m;
  const specialPair = 12n * m * (m - 1n);
  const total = star + doubleCenter + specialPair;
  const probability = Number(specialPair) / Number(total);
  console.log('r', r, 'n', r + h + 1, 'budget', budget, 'Pr(V|E)', probability.toFixed(6));
}
