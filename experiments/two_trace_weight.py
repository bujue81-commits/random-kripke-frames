"""Check one- and two-missing-trace counts by enumerating labelled frames.

The ordered second moment here uses exact row counts, refining the
upper bounds in SingletonOverlap.lean. All comparisons use integers.
"""
from fractions import Fraction
from itertools import combinations
from math import comb


def moments(n, k):
    """Return sums of Y and Y² over all words, Y counting marked k-sets."""
    q = 1 << k
    choices = comb(n, k)
    first = choices * k * (q - 1)**(n-k) * 2**((n-k)*n)
    second = 0
    for d in range(min(k, n-k) + 1):
        j = k - d
        h = 1 << d
        exterior = n - k - d
        free = 2**(exterior*n)
        pairs = choices * comb(k, j) * comb(n-k, d)
        # For each set pair count the mark choices. A mark private to
        # one set rules out one word in each opposite exclusive row.
        # Common exterior rows can violate both tests precisely when
        # the two singleton patterns coincide on the intersection.
        outside = q*h - 2*h
        same = j * h**(2*d) * (outside + 1)**exterior
        distinct = j*(j-1) * h**(2*d) * outside**exterior
        mixed = 2*j*d * (h*(h-1))**d * outside**exterior
        private = d*d * (h-1)**(2*d) * (outside + 1)**exterior
        second += pairs * free * (same + distinct + mixed + private)
    return first, second


def ready_count(n, k):
    """Sum over labelled blank exterior sets E, requiring every row to hit E."""
    return comb(n, k) * k * sum(
        comb(n-k, i) * (2**k-2)**(n-k-i) * (2**i-1)**n * 2**((n-k-i)*n)
        for i in range(n-k+1)
    )


def audit(n):
    sets = [(sum(1 << i for i in subset), [1 << i for i in subset])
            for k in range(1, n+1) for subset in combinations(range(n), k)]
    totals = [0] * (n+1)
    first = [0] * (n+1)
    second = [0] * (n+1)
    ready = [0] * (n+1)
    failures = 0
    for code in range(1 << (n*n)):
        rows = [(code >> (n*x)) & ((1 << n)-1) for x in range(n)]
        bad = False
        marks = [0] * (n+1)
        for mask, bits in sets:
            if any(row & mask for x, row in enumerate(rows) if mask >> x & 1):
                continue
            words = {row & mask for row in rows}
            missing = sum(bit not in words for bit in bits)
            if missing:
                reserve = sum(1 << x for x, row in enumerate(rows)
                              if not (mask >> x & 1) and not (row & mask))
                if all(row & reserve for row in rows):
                    ready[len(bits)] += missing
            marks[len(bits)] += missing
            totals[len(bits)] += comb(missing, 2)
            bad |= missing >= 2
        failures += bad
        for k, count in enumerate(marks):
            first[k] += count
            second[k] += count**2
    for s in range(1, n+1):
        assert (first[s], second[s]) == moments(n, s)
        assert ready[s] == ready_count(n, s)
        expected = comb(n, s) * comb(s, 2) * (2**s - 2)**(n-s) * 2**(n*(n-s))
        assert totals[s] == expected
        p = Fraction(2, 2**s)
        mass = comb(n, s) * p**s * (1-p)**(n-s)
        assert Fraction(expected, 2**(n*n)) == comb(s, 2) * mass / 2**s
    assert failures <= sum(totals)
    print(f"n={n}: {failures} bad frames, {sum(totals)} witnesses")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for order in range(1, 5):
        audit(order)
    print("Both placement moments and ready counts agree with exhaustive counts through order four.")
    for k in (2, 4, 6, 8):
        n = k * 2**k
        a, b = moments(n, k)
        words = 1 << (n*n)
        assert words <= 4*a
        assert words*b <= 16*a*a
        print(f"k={k}, n={n}: second-moment lower bound {a*a/(words*b):.6f}")
