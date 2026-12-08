// Run from the experiment directory or from the extracted review package.
const assert = require('node:assert/strict');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const { representatives, count, edge } = require('./eight_vertex_nonstar');

function closedRows(n, graph) {
  const rows = Array.from({length: n}, (_, i) => 1 << i);
  for (let u = 1; u < n; u++) {
    for (let v = 0; v < u; v++) {
      if (graph & edge(u, v)) {
        rows[u] |= 1 << v;
        rows[v] |= 1 << u;
      }
    }
  }
  return rows;
}

function partRows(sides) {
  return sides.map((side, i) => sides.reduce((row, other, j) =>
    side === other ? row : row | (1 << j), 1 << i));
}

function checkSmallOrder(n, expectedTypes) {
  let attaining = 0;
  const graphs = representatives(n);
  assert.equal(graphs.length, expectedTypes);
  const full = (1 << n) - 1;
  for (const graph of graphs) {
    const rows = closedRows(n, graph);
    const hub = rows.indexOf(full);
    if (hub >= 0 && rows.every((row, v) =>
      v === hub || row === ((1 << v) | (1 << hub)))) continue;
    const maps = count(rows);
    assert.ok(maps <= 2**(n-2));
    if (maps === 2**(n-2)) {
      const side = rows.map(row => row.toString(2).replace(/0/g, '').length === n-1);
      assert.equal(side.filter(Boolean).length, 2);
      assert.deepEqual(rows, partRows(side));
      attaining++;
    }
  }
  assert.equal(attaining, 1);
  console.log('Order', n, 'types checked', graphs.length, 'non-star maximum', 2**(n-2));
}

checkSmallOrder(6, 156);
checkSmallOrder(7, 1044);
for (const file of ['eight_vertex_nonstar.js', 'subcubic_relaxed.js']) {
  execFileSync(process.execPath, [path.join(__dirname, file)], {stdio: 'inherit'});
}
console.log('All finite proof certificates passed.');
