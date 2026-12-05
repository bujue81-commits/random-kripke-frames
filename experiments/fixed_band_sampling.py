"""Compare the normalized conditional mass with its left-end series."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def check(m):
    start, stop = 2**m, 2**(m + 1)
    z = Fraction(1, 3)
    flags = exact_budget_flags(start, stop, m, surplus)
    first_M = start + surplus(start)
    series = Fraction(0)
    # Round normalized terms individually to keep denominators manageable.
    scale = 10**12
    rounded = 0
    for r, flag in enumerate(flags, start):
        M = r + surplus(r)
        weights, double, pair = scaled_masses(M, m + int(flag), z)
        star = sum(weights)
        total = star + double + pair
        q = star / total
        if r == start:
            first_q = q
        else:
            u = M - previous_M
            common_ratio = (Fraction(M + 1, previous_M + 1)
                            * Fraction(1, 15)**u
                            * z**(u * previous_M + u * (u - 1) // 2))
            if common_ratio * max(star/previous_star, total/previous_total) >= Fraction(1, scale):
                raise AssertionError(('pooled tail ratio', r))
        previous_M, previous_star, previous_total = M, star, total
        rounded += (scale*q/first_q) // 1
        series += Fraction(1, 2**(M-first_M))
    lower = Fraction(rounded, scale)
    upper = lower + Fraction(stop-start, scale)
    if upper/(stop-start) >= 1 - Fraction(1, scale):
        raise AssertionError('ordering was not certified')
    print(f'm={m}: N Q/q_left in [{lower}, {upper}], '
          f'truncated series={float(series):.10f}, P > Q')


if __name__ == '__main__':
    for m in (8, 9, 10):
        check(m)
