"""Exact row checks and numerical diagnostics for the biased family."""
from fractions import Fraction
from itertools import product
from math import log


def check_rows(p):
    r = 1-p
    alpha = p/r
    for k in range(2, 6):
        for j in range(k+1):
            width = 2*k-j
            a = (1 << k)-1
            b = a << (k-j)
            masses = {}
            for row in range(1 << width):
                ones = row.bit_count()
                key = (row & a, row & b)
                masses[key] = masses.get(key, 0) + p**ones*r**(width-ones)
            for x, y in product(range(k), range(k-j, width)):
                X, Y = 1 << x, 1 << y
                assert sum(m for (i, _), m in masses.items() if i == X) == alpha*r**k
                joint = masses.get((X, Y), 0)
                assert joint <= alpha*r**width
                if j == k and x != y:
                    assert joint == 0


def endpoint(p):
    r = 1-p
    return 1-log(r)-p/r**2


if __name__ == '__main__':
    for p in (Fraction(1, 3), Fraction(9, 20), Fraction(99, 200)):
        check_rows(p)
    lo, hi = 0.45, 0.5
    assert endpoint(lo) > 0 > endpoint(hi)
    for _ in range(48):
        mid = (lo+hi)/2
        if endpoint(mid) > 0:
            lo = mid
        else:
            hi = mid
    print('sufficient range endpoint', lo, hi)
    r = 0.505
    alpha = (1-r)/r
    assert 1.5*r < 1/alpha < 1.5
    for a in (1.5*r, 1.5):
        value = 1+log(a)-alpha*a
        assert value < 0
        print('valley exponent', value)
