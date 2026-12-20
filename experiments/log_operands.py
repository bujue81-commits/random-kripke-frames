"""Independent finite checks for the logarithmic operand theorem.

A bit in a hit mask records existence of a successor, never multiplicity.
The profile test is finite. The comparison with the older recurrence
boundary uses the hand classifications only in the last step.
"""

from local_rules import RESULTS, closure, index, key, read_code, table
from refinement import refinement_counts
from test_assignments_audit import compatible, masks
from two_test_decision import profile_target, support


def fan_audit():
    checks = 0
    for n in range(4):
        for b in range(1 << n):
            for a in range(1 << n):
                if a & ~b:
                    continue
                d, m = a.bit_count(), b.bit_count()
                outside = [z for z in range(n) if not b >> z & 1]
                counts = {o: 0 for o in range(1 << n) if not o & ~b}
                for bits in range(1 << (n*n)):
                    found = {bits >> (n*z) & b for z in outside
                             if all(bits >> (n*x+z) & 1 for x in range(n) if a >> x & 1)}
                    for o in counts.keys() - found:
                        counts[o] += 1
                q = 1 << (d+m)
                assert all(q**(n-m)*v == (q-1)**(n-m)*(1 << (n*n))
                           for v in counts.values())
                checks += len(counts)
    assert checks == sum(5**i for i in range(4))
    print(f"Checked all {checks} directed requests on at most three vertices.")


def exact(rows):
    return bool(rows and {h for _, h in rows} <= masks(rows) and compatible(rows, 3))


def boundary():
    values = [exact(table(i)) for i in range(65536)]
    allowed = closure(values)
    minimal = [i for i, ok in enumerate(allowed) if ok and
               all(not allowed[i ^ (1 << j)] for j in range(16) if i >> j & 1)]
    maximal = [i for i, ok in enumerate(allowed) if not ok and
               all(allowed[i | (1 << j)] for j in range(16) if not i >> j & 1)]
    for i, ok in enumerate(allowed):
        assert ok == any(i & p == p for p in minimal)
        assert ok != any(i & q == i for q in maximal)
    for p in minimal:
        rows = table(p)
        assert values[p]
        assert support(*profile_target(rows)) == rows
    assert sum(values) == 25165 and sum(allowed) == 63328
    print(f"Two letters: {sum(values)} exact profile supports, {sum(allowed)} allowed rules.")
    print(f"Boundary: {len(minimal)} minimal positive, {len(maximal)} maximal negative.")

    lines = (RESULTS/'two_bit_rules.txt').read_text(encoding='utf-8').splitlines()
    prior = {index(read_code(code)) for code in lines[1:lines.index('')]}
    recurrent = closure([i in prior for i in range(65536)])
    assert len(prior) == 46 and sum(recurrent) == 63892
    assert all(not l or r for l, r in zip(allowed, recurrent, strict=True))
    assert len(prior & set(minimal)) == 13
    print(f"Comparison to the hand recurrence boundary: {sum(recurrent)-sum(allowed)} rules left.")
    return (['Minimal rules with a profile witness'] + sorted(key(table(i)) for i in minimal)
            + ['', 'Maximal rules without a profile witness']
            + sorted(key(table(i)) for i in maximal)
            + ['', 'Minimal recurrent rules without a profile witness (hand boundary)']
            + sorted(key(table(i)) for i in prior if not allowed[i]))


def five():
    # 0 core, 2 mark, 1/3/4 exterior with hits 0, core, both.
    edges = [26, 26, 26, 27, 31]
    labels = [1, 0, 2, 0, 0]
    rows = support([{j for j in range(5) if row >> j & 1} for row in edges], labels)
    assert rows == {(1, 0), (2, 0), (0, 0), (0, 1), (0, 3)}
    assert not exact(rows)
    assert refinement_counts(labels, edges) == (3, 5)
    print("Five-point witness separates all vertices in round one.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    fan_audit()
    five()
    assert boundary() == (RESULTS/'log_operand_rules.txt').read_text(encoding='utf-8').splitlines()
