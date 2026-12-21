"""Finite checks for the two cases of the nested seven-row projection."""
from fractions import Fraction
from itertools import product

RULE = 0x0181004100000090


def check_assignments(n):
    full = (1 << n) - 1
    witnesses = [0, 0, 0]
    for g in product(range(1 << n), repeat=n):
        miss = [sum(1 << i for i, row in enumerate(g) if not row & s) for s in range(full+1)]
        for memberships in product((0, 4, 6, 7), repeat=n):
            a, d, t = [sum(1 << i for i, m in enumerate(memberships) if m == k)
                       for k in (7, 6, 4)]
            sets = (a, a | d, a | d | t)
            hits = [sum(1 << j for j, s in enumerate(sets) if row & s) for row in g]
            if any(not (RULE >> (8*m + h) & 1) for m, h in zip(memberships, hits)):
                continue
            kernel = miss[sets[2]]
            if kernel == miss[kernel]:
                witnesses[0] += 1
                continue
            assert any(t >> i & 1 and row & d for i, row in enumerate(g))
            witnesses[min(t.bit_count(), 2)] += 1
            assert not (a & ~miss[sets[2]]) and not (t & ~miss[a])
            for i, row in enumerate(g):
                if not row & a and any(a >> x & 1 and g[x] >> i & 1 for x in range(n)):
                    assert not (row & d)
                    if t.bit_count() == 1:
                        assert row & t
    return witnesses


def exterior_count(a, j):
    # The selected external row, all A-to-row bits, and one bit to v.
    good = 0
    for inward, outward, to_v, to_t in product(range(1 << a), range(1 << a),
                                               range(2), range(1 << j)):
        good += int(not inward or bool(outward) or (not to_v and (j == 2 or bool(to_t))))
    q = Fraction(1, 1 << a)
    beta = Fraction(3, 4) if j == 1 else Fraction(1, 2)
    assert Fraction(good, 1 << (2*a+j+1)) == 1-beta*q*(1-q)


def check_two_points_needed():
    # A, D, T, T, exterior, exterior. All but A have loops.
    g = (48, 3, 6, 10, 20, 40)
    memberships = (7, 6, 4, 4, 0, 0)
    for row, m in zip(g, memberships):
        hit = sum(1 << j for j, s in enumerate((1, 3, 15)) if row & s)
        assert RULE >> (8*m+hit) & 1
    assert all(s != sum(1 << i for i, row in enumerate(g) if not row & s) for s in range(64))
    assert g[0] == 48 and not (g[4] & g[5] & 12)


def audit():
    check_two_points_needed()
    for a in range(8):
        for j in (1, 2):
            exterior_count(a, j)
    for j, theta in ((1, Fraction(93, 128)), (2, Fraction(31, 64))):
        assert theta ** 4 * (1 << (3*j-1)) > 1
    print("Nested seven-row assignments (kernel, singleton T, larger T):")
    for n in range(1, 4):
        counts = check_assignments(n)
        assert counts == {1: [3, 0, 0], 2: [33, 0, 0], 3: [1251, 144, 0]}[n]
        print(n, counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    audit()
