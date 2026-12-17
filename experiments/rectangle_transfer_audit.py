"""Exhaust the rectangle obstruction and common-predecessor moments."""
from collections import Counter
from math import comb
from fractions import Fraction


def cover(sets, full):
    """Minimum number of supports needed, plus one realizing list of operands."""
    best = {0: ()}
    for mask in range(full):
        if mask in best:
            for support, operand in sets.items():
                new = mask | support
                if new not in best or len(best[new]) > len(best[mask]) + 1:
                    best[new] = best[mask] + (operand,)
    return best.get(full)


def check(n):
    total = 2**(n*n)
    full = (1 << n) - 1
    vertices = range(n)
    subs = range(1, full + 1)
    counts = Counter()
    first, second = [0] * (n + 1), [0] * (n + 1)
    basic_hits = 0
    for word in range(total):
        rows = [(word >> (n*x)) & full for x in vertices]
        completed = [tuple(full if x == c else r | (1 << c) for x, r in enumerate(rows))
                     for c in vertices]
        missing = [sum(1 << x for x in vertices if not rows[x] & a)
                   for a in range(full + 1)]
        rectangles, changes = {}, {}
        for a in subs:
            b = missing[a]
            # Exhaust every nonempty left side of an empty directed rectangle.
            while b:
                rectangles[a | b] = a
                b = (b - 1) & missing[a]
            # Independently evaluate each diamond before and after completion.
            changed = 0
            for c, new in enumerate(completed):
                if any(bool(u & a) != bool(v & a) for u, v in zip(rows, new)):
                    changed |= 1 << c
            assert changed == (a | missing[a] if missing[a] else 0)
            if changed:
                changes[changed] = a

        witness = cover(rectangles, full)
        other = cover(changes, full)
        central = any(tuple(rows) == new for new in completed)
        assert (witness is None) == (other is None) == central
        if central:
            counts["inf"] += 1
        else:
            d = len(witness)
            assert len(other) == d
            counts[d] += 1
            # The universal separator has true premises and false conclusion.
            assert all(a and missing[a] for a in witness)
            assert not any(all(not (a & (1 << x)) and rows[x] & a for a in witness)
                           for x in vertices)

        failures = [0] * (n + 1)
        for s in subs:
            k = s.bit_count()
            pred = sum(1 << x for x, r in enumerate(rows) if r & s == s)
            if pred == 0:
                failures[k] += 1
                assert witness is not None and len(witness) <= k
            if any((pred & (1 << x)) and not (rows[x] & pred) for x in vertices):
                basic_hits += 1
                assert witness is not None and len(witness) <= k + 1
        for k in range(1, n + 1):
            first[k] += failures[k]
            second[k] += failures[k] ** 2

    for k in range(1, n + 1):
        u = Fraction(1, 2**k)
        e = comb(n, k) * (1 - u)**n
        e2 = comb(n, k) * sum(comb(k, j) * comb(n-k, k-j)
                              * (1 - 2*u + u*u * 2**j)**n for j in range(k + 1))
        assert first[k] == total * e and second[k] == total * e2
    print(f"n={n} minimum distinct local tests={dict(counts)} basic witnesses={basic_hits}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for size in range(1, 5):
        check(size)
