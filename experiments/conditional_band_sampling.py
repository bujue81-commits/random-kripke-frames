"""Certify conditional star shares for two ways of sampling a complete band."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def compare(m=10, z=Fraction(49054, 100000)):
    start, stop = 2**m, 2**(m+1)
    flags = exact_budget_flags(start, stop, m, surplus)
    scale = 10**16
    sum_floor = 0
    first_share = None
    previous_total = None
    # M increases at least once per label. z^M <= z^M_start at every step.
    first_M = start + surplus(start)
    if 2 * z**first_M * 10**5 >= Fraction(1, 10**400):
        raise AssertionError('insufficient suppression from empty pairs')
    for r, flag in enumerate(flags, start):
        M = r + surplus(r)
        weights, double, pair = scaled_masses(M, m + int(flag), z)
        star = sum(weights)
        total = star + double + pair
        share = star / total
        sum_floor += (scale * share) // 1
        if previous_total is None:
            first_share = share
        elif total >= 10**5 * previous_total:
            raise AssertionError(('rescaled mass ratio exceeds bound', r))
        # h=floor((2log2-1)r) increases by at most one; (M'+1)/(M+1)<2.
        previous_total = total
    mean_lower = Fraction(sum_floor, scale*(stop-start))
    mean_upper = mean_lower + Fraction(1, scale)
    geometric_ratio = Fraction(1, 10**400)
    tail_bound = geometric_ratio / (1 - geometric_ratio)
    for label, lo, hi in (
        ('uniform labels, then conditional frames', mean_lower, mean_upper),
        ('pooled frames conditioned on E', first_share-tail_bound, first_share+tail_bound),
    ):
        precision = 10**9
        left, right = (precision*lo)//1, (precision*hi)//1
        if left != right:
            raise AssertionError('increase output interval precision')
        print(f'{label}: star share in [{left}/{precision}, {left+1}/{precision}]')
    print(f'P(label > {start} | pooled E) < 2e-400')


if __name__ == '__main__':
    compare()
