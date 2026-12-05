"""Certify three disjoint crossing intervals for a single complete band."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def difference_bounds(flags, z):
    start = 1024
    loop = Fraction(1, 10**8)
    scale = 10**18
    floor_sum = 0
    previous_total = None
    epsilon = Fraction(1, scale)
    for r, flag in enumerate(flags, start):
        M = r + surplus(r)
        weights, double, pair = scaled_masses(M, 10 + int(flag), z, loop=loop)
        star = sum(weights)
        total = star + double + pair
        share = star/total
        floor_sum += (scale*share)//1
        if previous_total is None:
            first_share = share
        else:
            # M rises by at least one. The remaining common-factor ratio
            # is bounded by 2*z**previous_M since loop*beta < 1.
            if 2*z**(start + surplus(start))*total >= epsilon*previous_total:
                raise AssertionError(('raw mass ratio', r))
        previous_total = total
    mean_floor = Fraction(floor_sum, scale*len(flags))
    tail = epsilon/(1-epsilon)
    return first_share-tail-mean_floor-epsilon, first_share+tail-mean_floor


if __name__ == '__main__':
    flags = exact_budget_flags(1024, 2048, 10, surplus)
    for numerator, sign in ((49380, 1), (49381, -1), (49611, -1),
                            (49612, 1), (49742, 1), (49743, -1)):
        z = Fraction(numerator, 100000)
        lo, hi = difference_bounds(flags, z)
        if not (lo > 0 if sign > 0 else hi < 0):
            raise AssertionError(('crossing endpoint', z))
        print(f'z={float(z):.5f}, sign={sign:+d}, P-Q approx {float((lo+hi)/2):.8g}')
