"""Verify a near-rational irrational band and the explicit decimal return bounds."""
from fractions import Fraction
from math import ceil, factorial, isqrt

from linear_budget_words import exact_budget_flags


def surplus(r):
    # alpha = 1/2 + sqrt(2)/10^7. The denominator is even.
    return (5_000_000*r + isqrt(2*r*r)) // 10_000_000


def certify_band():
    lo, hi = Fraction(5828116, 10**7), Fraction(5828119, 10**7)
    def partial(t):
        return sum(t**j/(j+1) for j in range(1, 51))
    if not (partial(lo) + lo**51/(1-lo) < Fraction(1, 2)
            and partial(hi) > Fraction(1, 2) + Fraction(2, 10**7)):
        raise AssertionError('tilt bracket')
    for k, expected in ((13, 1118), (14, 1917)):
        if ceil(lo**-k) != expected or ceil(hi**-k) != expected:
            raise AssertionError('band endpoints')
    flags = exact_budget_flags(1118, 1917, 13, surplus)
    pairs = list(zip(flags, flags[2:]))
    if ('1', '0') in pairs:
        raise AssertionError('a high budget fell after two steps')
    observed = sorted({flags[i:i+3] for i in range(len(flags)-2)})
    print('r=1118..1916, lag-two pairs:', len(pairs), 'observed triples:', observed)


def check_return_bounds():
    for n in range(2, 8):
        q = 10**factorial(n)
        # The remaining positive decimal tail after n+1 is bounded by its
        # full geometric envelope in decimal positions.
        first = Fraction(q, 10**factorial(n+1))
        upper = first * Fraction(10, 9)
        if first != Fraction(1, q**n) or not upper < Fraction(2, q**n):
            raise AssertionError(n)
    print('Checked positive-return enclosures for factorial truncations 2..7.')


if __name__ == '__main__':
    certify_band()
    check_return_bounds()
