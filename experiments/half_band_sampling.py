"""Check complementary star probabilities for fixed empty-pair laws."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def compare(start, flags, m, z):
    scale = 10**12
    rounded = [0, 0]
    beta_loop = (1-z)/10
    for d, high in enumerate(flags):
        r = start + d
        M = r + surplus(r)
        weights, double, pair = scaled_masses(M, m + int(high), z)
        exceptional = double + pair
        total = sum(weights) + exceptional
        share = exceptional / total
        if d == 0:
            first_share = share
        else:
            u = M - last_M
            common = (Fraction(M+1, last_M+1) * beta_loop**u
                      * z**(u*last_M + u*(u-1)//2))
            if common * max(exceptional/last_exceptional, total/last_total) >= 1/Fraction(scale):
                raise AssertionError(('pooled mass ratio', r, z))
        rounded[int(high)] += (scale * share / first_share) // 1
        last_M, last_exceptional, last_total = M, exceptional, total
    n = len(flags)
    upper_mean = Fraction(sum(rounded) + n, scale*n)
    if upper_mean >= 1 - Fraction(1, scale):
        raise AssertionError(('ordering not certified', m, z))
    print(f'm={m}, z={z}, low count={n-sum(flags)}, '
          f'normalized low sum={rounded[0]/scale:.6f}, '
          f'normalized high sum={rounded[1]/scale:.6f}, P < Q')


if __name__ == '__main__':
    for m in (8, 9, 10):
        start = 2**m
        flags = list(map(int, exact_budget_flags(start, 2*start, m, surplus)))
        for z in (Fraction(1, 2), Fraction(2, 3)):
            compare(start, flags, m, z)
