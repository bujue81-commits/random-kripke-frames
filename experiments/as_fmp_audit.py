"""Finite cross-checks only. No asymptotic conclusion is inferred from these."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def profile(rows):
    m = len(rows)
    tags = list(product(range(1 << m), repeat=2))
    old = [row | sum(1 << (m+j) for j, (incoming, _) in enumerate(tags)
                     if incoming >> i & 1) for i, row in enumerate(rows)]
    bulk = ((1 << len(tags))-1) << m
    return tags, old + [bulk | out for _, out in tags]


def modal_types(rows, colour):
    # Distinct atomic colours at all old points distinguish every valuation.
    result = list(colour)
    for _ in range(2):
        result = [(colour[i], frozenset(t for j, t in enumerate(result) if row >> j & 1))
                  for i, row in enumerate(rows)]
    return result


def check_assignment(rows, tags, ext, p):
    m = len(rows)
    h = [bool(row & p) for row in rows]
    paired = [i for i in range(m) if p >> i & 1 and h[i]]
    misses = [i for i in range(m) if not (p >> i & 1) and not h[i]]
    if not paired and not misses:
        assert all(bool(p >> i & 1) != h[i] for i in range(m))
        # The cell with two empty masks sees exactly the complete bulk.
        assert ext[m] == ((1 << len(tags))-1) << m
        return 1
    if paired:
        b = paired[0]
        d = b if all(h) else next(i for i in range(m) if h[i] and not (p >> i & 1))
        new = [b if tag == (0, 1 << b) else d for tag in tags]
    else:
        new = [h.index(True) if out & p else misses[0] for _, out in tags]
    colours = list(range(m)) + new
    lifted = sum(1 << i for i, c in enumerate(colours) if p >> c & 1)
    assert all(bool(row & lifted) == h[c] for row, c in zip(ext, colours, strict=True))
    return 0


def profiles():
    tests = kernels = centres = 0
    for m in range(1, 4):
        full = (1 << m)-1
        for rows in product(range(full+1), repeat=m):
            if any(not any(row >> i & 1 and rows[i] >> j & 1 for i in range(m))
                   for row in rows for j in range(m)):
                continue
            tags, ext = profile(rows)
            for p in range(1 << m):
                tests += 1
                kernels += check_assignment(rows, tags, ext, p)
            for c, row in enumerate(rows):
                if row == full and all(r >> c & 1 for r in rows):
                    colours = list(range(m)) + [
                        out.bit_length()-1 if not inc and out.bit_count() == 1 else c
                        for inc, out in tags]
                    assert modal_types(ext, colours)[:m] == modal_types(rows, range(m))
                    centres += 1
    print(f"Checked {centres} centred expansions, {tests} one-test tables, {kernels} kernels")


def marked(n):
    assert n in (10, 12)
    rows = []
    for i in range(n):
        targets = set(range(4, n))
        if i >= 4:
            targets.add(1)
        if i >= 3 and i % 2:
            targets.add(0)
        if i and i not in (6, 7, 10, 11):
            targets.add(2)
        if i and i not in (8, 9, 10, 11):
            targets.add(3)
        rows.append(targets)
    return rows


def recover(rows, x, unmarked):
    core = unmarked | {x}
    assert all(not rows[i] & core for i in core)
    outside = set(range(len(rows))) - core
    residual = {y for y in outside if not rows[y] & unmarked}
    assert not rows[x] & residual
    groups = [{y for y in residual if (x in rows[y]) == b} for b in (0, 1)]
    labels = []
    for y, row in enumerate(rows):
        if y in core:
            labels.append(int(y != x))
        elif y in residual:
            labels.append(2 + int(x in row))
        else:
            missed = sum(1 << i for i, g in enumerate(groups) if not row & g)
            labels.append(4 + 2*missed + int(x in row))
    return labels


def quotient_checks():
    rng = Random(1421)
    for n in (10, 12):
        target = marked(n)
        assert target[5] == set(range(n)) and all(5 in row for row in target)
        assert all(1 in target[j] for j in target[0])
        for _ in range(100):
            labels = list(range(n)) + [rng.randrange(1, n) for _ in range(20)]
            cells = [[i for i, t in enumerate(labels) if t == j] for j in range(n)]
            rows = [set().union(*(rng.sample(cells[t], rng.randint(1, len(cells[t])))
                                  for t in target[i])) for i in labels]
            recovered = recover(rows, 0, set(cells[1]))
            assert recovered == labels
            for i, row in enumerate(rows):
                assert {recovered[j] for j in row} == target[recovered[i]]
    print("Checked 200 finite lifts of the ten- and twelve-point frames")


def moment_checks():
    # Exact first and second moments on every labelled graph through n=4.
    # The upper bound ignores tests inside the union of two candidates.
    for n in range(2, 5):
        totals = [0]*(n+1)
        seconds = [0]*(n+1)
        candidates = []
        for k in range(2, n+1):
            for group in combinations(range(n), k):
                mask = sum(1 << x for x in group)
                candidates.append((group, mask))
        for rows in product(range(1 << n), repeat=n):
            counts = [0]*(n+1)
            for group, mask in candidates:
                if any(rows[i] & mask for i in group):
                    continue
                for x in group:
                    rest = mask ^ (1 << x)
                    if all(rows[y] & rest for y in range(n) if rows[x] >> y & 1):
                        counts[len(group)] += 1
            for k, value in enumerate(counts):
                totals[k] += value
                seconds[k] += value**2
        for k in range(2, n+1):
            q = Fraction(1, 2**k)
            mean = k*comb(n, k)*q**k*(1-q)**(n-k)
            assert mean == Fraction(totals[k], 2**(n*n))
            upper = mean + k*(k-1)*comb(n, k)*q**k*(1-2*q+q/4)**(n-k)
            for j in range(max(0, 2*k-n), k):
                pairs = k*k*comb(n, k)*comb(k, j)*comb(n-k, k-j)
                upper += (Fraction(pairs, 2**(2*k*k-j*j))
                          * (1-2*q+q*q*2**j)**(n-2*k+j))
            assert Fraction(seconds[k], 2**(n*n)) <= upper
    print("Checked marked-set moments on all 66,064 labelled frames of orders 2 to 4")


def overlap_checks():
    # For one outside vertex y, enumerate y -> union and the marks -> y.
    count = 0
    for k in range(2, 5):
        q = Fraction(1, 2**k)
        for j in range(k+1):
            a = (1 << k)-1
            b = a << (k-j)
            size = 2*k-j
            for x in range(k):
                for z in range(k-j, size):
                    marks = sorted({x, z})
                    xy = 1 << (size + marks.index(x))
                    zy = 1 << (size + marks.index(z))
                    total = 1 << (size+len(marks))
                    both = sum(1 for w in range(total) if w & xy and w & zy
                               and not w & (a ^ (1 << x)) and not w & (b ^ (1 << z)))
                    prob = Fraction(both, total)
                    assert prob <= q*q*2**j
                    if j == k and x != z:
                        assert prob == q/4
                    count += 1
    print(f"Checked {count} ordered mark and overlap patterns by exact bit enumeration")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    profiles()
    quotient_checks()
    overlap_checks()
    moment_checks()
