"""Check the F0001 lower construction against all successor-image equalities."""

from itertools import combinations, product
from math import comb, factorial


def construction(d, m, extra):
    n = d*m + extra
    full = (1 << n) - 1
    parts = [((1 << m)-1) << (i*m) for i in range(d)]
    padding = full ^ ((1 << (d*m))-1)
    rows = [(parts[v//m] | padding) ^ (1 << v) for v in range(d*m)]
    rows.extend(full ^ (1 << v) for v in range(d*m, n))
    for shift, (i, j) in enumerate(combinations(range(d), 2), 1):
        for x in range(m):
            u = i*m + x
            for y in (x, (x+shift) % m):
                v = j*m + y
                rows[u] |= 1 << v
                rows[v] |= 1 << u
    return rows


def valid_a_fibre(rows, chosen):
    a = sum(1 << v for v in chosen)
    c = sum(1 << v for v, row in enumerate(rows) if row & a)
    if a & c:
        return False
    b = ((1 << len(rows))-1) ^ (a | c)
    if not (b and c):
        return False
    for v, row in enumerate(rows):
        hits = (bool(row & a), bool(row & b), bool(row & c))
        if (1 << v) & a:
            expected = (False, False, True)
        elif (1 << v) & b:
            expected = (False, True, True)
        else:
            expected = (True, True, True)
        if hits != expected:
            return False
    return True


def audit(d, m, extra):
    rows = construction(d, m, extra)
    gap = 3 * comb(d, 2)
    t = d-1
    separated = 0
    valid = 0
    for used in combinations(range(d), t):
        # Simultaneous cyclic translation is an automorphism, including with padding.
        for tail in product(range(m), repeat=t-1):
            positions = (0, *tail)
            far = all(min(abs(x-y), m-abs(x-y)) > gap for x, y in combinations(positions, 2))
            points = [part*m + pos for part, pos in zip(used, positions)]
            success = valid_a_fibre(rows, points)
            if far:
                assert success, (d, m, used, positions)
                separated += m
            if success:
                valid += m
    predicted = d*m*factorial(t-1)*comb(m-t*gap-1, t-1)
    assert separated == predicted
    print(f"d={d}, n={len(rows)}, separated maps={separated}, "
          f"all successful size-{t} base transversals={valid}")


if __name__ == "__main__":
    for parameters in [(2, 11, 0), (3, 29, 0), (3, 29, 2), (3, 61, 1),
                       (4, 71, 0), (4, 71, 3)]:
        audit(*parameters)
