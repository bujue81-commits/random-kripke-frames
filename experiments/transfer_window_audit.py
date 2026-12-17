"""Exact, small independent checks for TRANSFER_WINDOW.md.

Demand numbers 0..n-1 denote columns, n..2n-1 denote rows.
Checks conditional independence at overlapping supports in a biased model,
including a vertex carrying both signs and every loop configuration.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb


def edge_mask(n, z, signed):
    columns = {n*z + i for i in signed if i < n}
    rows = {n*(i-n) + z for i in signed if i >= n}
    return sum(1 << bit for bit in columns | rows)


def signed_trials(n, demands):
    """Generate masks by set union so opposite signs can share one loop."""
    masks = []
    for z in range(n):
        mask = 0
        for i in demands:
            mask |= 1 << (n*z + i if i < n else n*(i-n) + z)
        assert mask == edge_mask(n, z, demands)
        masks.append(mask)
    return masks


def root_check(n, word, root, columns):
    def sees(x, y):
        return (word >> (n*x + y)) & 1

    first = [a for a in columns if sees(root, a)]
    children = {a: [] for a in first}
    for a in columns:
        if a not in first:
            parent = next((b for b in first if sees(b, a)), None)
            if parent is None:
                return False
            children[parent].append(a)

    # Evaluate operands at singleton letters, including all assigned children.
    operands = {i: {y for y in range(n) if y == i and
                    all(sees(y, j) for j in children.get(i, []))} for i in columns}

    def hit(x, i):
        return any(sees(x, y) for y in operands[i])

    assert all(hit(root, i) for i in first)
    goal = any(sees(root, z) and all(hit(z, i) for i in columns) for z in range(n))
    assert goal == any(sees(root, z) and all(sees(z, i) for i in columns)
                       for z in range(n))
    return True


def check_moments(n, d):
    vertices = set(range(n))
    patterns = list(combinations(range(2*n), d))
    supports = [{i % n for i in s} for s in patterns]
    trials = [signed_trials(n, s) for s in patterns]
    pairs = list(combinations_with_replacement(range(len(patterns)), 2))
    totals = [Counter() for _ in patterns]
    joints = {pair: Counter() for pair in pairs}
    usable = [Counter() for _ in patterns]
    defects = Counter()
    routes = 0
    for word in range(1 << (n*n)):
        ones = word.bit_count()
        passed = []
        for idx, s in enumerate(patterns):
            outside = vertices - supports[idx]
            good = {z for z, mask in enumerate(trials[idx]) if word & mask == mask}
            if good & outside:
                continue
            totals[idx][ones] += 1
            passed.append(idx)
            cols, rows = [a for a in s if a < n], [a-n for a in s if a >= n]
            # Independently evaluate the conclusion on the signed valuation.
            q = {h: {z for z in vertices if not word & (1 << (n*h+z))} for h in rows}
            candidates = {z for z in vertices if
                          all(word & (1 << (n*z+a)) for a in cols)
                          and all(z not in q[h] for h in rows)}
            assert candidates == good
            if not good:
                usable[idx][ones] += 1
                if len(rows) == 1 and rows[0] not in cols:
                    routes += root_check(n, word, rows[0], cols)
            for i in s:
                private = {z for z in outside if all(
                    word & (1 << (n*z+a if a < n else n*(a-n)+z)) for a in s if a != i)}
                if not private:
                    defects[idx, i, None, ones] += 1
                if i >= n:
                    for x in vertices - {i-n}:
                        if not any(word & (1 << (n*x+z)) for z in private):
                            defects[idx, i, x, ones] += 1
        for pair in combinations_with_replacement(passed, 2):
            joints[pair][ones] += 1

    for p in (Q(1, 3), Q(1, 2), Q(2, 3)):
        q, u = 1-p, p**d
        weights = [p**k * q**(n*n-k) for k in range(n*n+1)]

        def prob(counts):
            return sum(c*weights[i] for i, c in counts.items())

        for a, s in enumerate(patterns):
            h = len(supports[a])
            assert prob(totals[a]) == (1-u)**(n-h)
            assert prob(usable[a]) >= prob(totals[a])*(1-d*p**(d-1))
            for i in s:
                roots = [None] + (list(vertices - {i-n}) if i >= n else [])
                for x in roots:
                    failure = sum(w * defects[a, i, x, k] for k, w in enumerate(weights))
                    assert failure <= (1-u-q*u)**(n-h)

        for (a, b), counts in joints.items():
            dist = len(set(patterns[a]) - set(patterns[b]))
            # Exact factor from the outside followed by direct enumeration of
            # the internal edges actually inspected by the two remaining tests.
            support = supports[a] | supports[b]
            tests = [trials[i][z] for i in (a, b) for z in support - supports[i]]
            bits = sorted({j for mask in tests for j in range(n*n) if mask >> j & 1})
            internal = 0
            for vector in product((0, 1), repeat=len(bits)):
                edges = sum(v << j for v, j in zip(vector, bits))
                if all(edges & mask != mask for mask in tests):
                    internal += p**sum(vector) * q**(len(bits)-sum(vector))
            assert prob(counts) == (1-2*u+u*p**dist)**(n-len(support)) * internal
    print(f"n={n} d={d} signed patterns={len(patterns)} pairs={len(pairs)} "
          f"routed refutations={routes} biases=3")


def check_doubled():
    count = 0
    # Positive association for repeated and intersecting one- and two-bit tests.
    sets = [mask for mask in range(16) if mask.bit_count() in (1, 2)]
    for p in (Q(1, 3), Q(1, 2), Q(2, 3)):
        weights = [p**x.bit_count() * (1-p)**(4-x.bit_count()) for x in range(16)]
        for tests in combinations_with_replacement(sets, 4):
            j = sum(t.bit_count() == 2 for t in tests)
            mass = sum(w for x, w in enumerate(weights) if all(x & t for t in tests))
            assert mass >= p**4 * (2-p)**j
            count += 1
    print(f"Repeated or overlapping demand lists checked={count}")


def check_clusters():
    count = 0
    for d in (2, 3):
        sets = [sum(1 << i for i in s) for s in combinations(range(6), d)]
        for p in (Q(1, 3), Q(1, 2), Q(2, 3)):
            weights = [p**x.bit_count() * (1-p)**(6-x.bit_count()) for x in range(64)]
            for triple in combinations(sets, 3):
                hit = sum(w for x, w in enumerate(weights) if any(x & t == t for t in triple))
                for m in range(1, d+1):
                    edges = sum((a & ~b).bit_count() < m for a, b in combinations(triple, 2))
                    c, t = [(3, 0), (2, 1), (1, 1), (1, 1)][edges]
                    assert hit >= (c+(1-p)*t-3*p**m)*p**d
                    count += 1
    print(f"Three-set cluster inequalities checked={count}")


def check_counts():
    for n in range(2, 9):
        for d in range(1, n+1):
            kinds = Counter()
            for s in combinations(range(2*n), d):
                columns = {i for i in s if i < n}
                rows = {i-n for i in s if i >= n}
                kinds[len(rows), len(rows-columns)] += 1
            assert sum(kinds.values()) == comb(2*n, d)
            assert kinds[1, 1] == n*comb(n-1, d-1)
            assert kinds[0, 0] == comb(n, d)
            for r in range(1, d+1):
                assert kinds[r, 0] + kinds[r, 1] <= n*comb(n, d-r)*comb(d-r, r-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for k in (1, 2, 3):
        check_moments(3, k)
    check_doubled()
    check_clusters()
    check_counts()
