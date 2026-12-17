"""Exact finite checks of the two counting arguments in FAIR_SEPARATION.md."""
from itertools import product
from math import comb, factorial, prod


def missed_lengths(rows):
    """Iterate the missed-set operator from each possible labelled first set."""
    n = len(rows)
    miss = [sum(1 << x for x, row in enumerate(rows) if not (row & s))
            for s in range(1 << n)]
    for start in range(1, 1 << n):
        seen = 0
        s = start
        length = 0
        while s and not (seen & s):
            seen |= s
            length += 1
            s = miss[s]
        if s == start:
            yield length


def profile_check(n, m, count):
    """Compare the enumeration with disjoint profiles and the relaxed sum."""
    words = 1 << (n*n)
    exact = upper = 0
    for sizes in product(range(1, n+1), repeat=m):
        # Traverse in the direction of N. A block of a columns has b empty rows.
        weights = prod((2**a-1)**(n-b) * 2**((n-a)*n)
                       for a, b in zip(sizes, sizes[1:] + sizes[:1]))
        upper += weights * prod(comb(n, a) for a in sizes)
        if sum(sizes) <= n:
            ways = factorial(n) // (factorial(n-sum(sizes))
                                    * prod(factorial(a) for a in sizes))
            exact += ways * weights
    assert count * words**(m-1) == exact <= upper


def check_relations(n):
    mask = (1 << n) - 1
    witnesses = [0] * (n+1)
    events = [0] * (n+1)
    repairs = [0] * n
    for w in range(1 << (n*n)):
        rows = [(w >> (x*n)) & mask for x in range(n)]
        lengths = list(missed_lengths(rows))
        for m in lengths:
            witnesses[m] += 1
        for m in set(lengths):
            events[m] += 1
        # Fixed singleton peripheral fibres 0,...,m-1. Repair into column
        # zero. Every row must see the centre and exactly its allowed labels.
        for m in range(1, n):
            periphery = (1 << m) - 1
            if all(row >> m and row & periphery ==
                   (periphery ^ (1 << (x+1) if x+1 < m else 0))
                   for x, row in enumerate(rows)):
                repairs[m] += 1
    for m in range(1, n+1):
        profile_check(n, m, witnesses[m])
        # Each cyclic rotation contributes another labelled first set.
        assert m * events[m] <= witnesses[m] and witnesses[m] % m == 0
        if m < n:
            assert repairs[m] == (2**(n-m)-1)**n
    print(f"n={n}  missed-cycle events by length {events[1:]}, "
          f"ordered witnesses {witnesses[1:]}, fixed repairs {repairs[1:]}")


def check_overlap(m, a, hole):
    """Fix the first choice by symmetry within each pool of b candidates."""
    b = 2
    H = ((m-1)*a + m-1) // m
    q = 2**H
    edges = [(i, (i+1) % m) for i in range(m) if (i+1) % m != hole]

    def missing(choice):
        return {((x, choice[x]), (y, choice[y])) for i, j in edges
                for x in range(i*a, (i+1)*a) for y in range(j*a, (j+1)*a)}

    first = missing((0,) * (m*a))
    assert len(first) == (m-1)*a*a
    total = relaxed = 0
    for other in product(range(b), repeat=m*a):
        k = [other[i*a:(i+1)*a].count(0) for i in range(m)]
        shared = len(first & missing(other))
        assert shared == sum(k[i]*k[j] for i, j in edges)
        assert m * shared <= (m-1) * a * sum(k)
        total += 2**shared
        relaxed += q**sum(k)
    assert total <= relaxed == (b-1+q)**(m*a) <= (b+q)**(m*a)
    return b**(m*a)


def check_parameters(m, s):
    # Factor out 2^H before testing the layout to keep integers small.
    a = 3*m*s
    H = 3*(m-1)*s
    assert (m-1)*a == m*H
    assert 2*m*a <= 2**s
    assert m*a*2**s + a <= 2**(2*s)
    assert 4*(m+1) <= 2**(a-H-2*s)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for size in range(1, 5):
        check_relations(size)
    cases = sum(check_overlap(m, a, hole)
                for m in range(1, 5) for a in (1, 2) for hole in range(m))
    for length in range(1, 65):
        minimum = max(4, 6*length*length, 4*(length+1))
        for scale in (minimum, minimum+1, minimum*2):
            check_parameters(length, scale)
    print(f"Verified {cases} overlap cases and 192 choices of repair parameters.")
