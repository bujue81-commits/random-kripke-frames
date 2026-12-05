"""Prove a derivative sign throughout the finite middle crossing interval."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def check():
    left, right = Fraction(49611, 100000), Fraction(49612, 100000)
    loop = Fraction(1, 10**8)
    flags = exact_budget_flags(1024, 2048, 10, surplus)
    scale = 10**6
    upper_sum = 0
    previous_min = None
    for r, flag in enumerate(flags, 1024):
        M = r + surplus(r)
        j = 10 + int(flag)
        weights, u_max, v_max = scaled_masses(M, j, left, loop=loop)
        _, u_min, v_min = scaled_masses(M, j, right, loop=loop)
        star = sum(weights)
        minimum = star + u_min + v_min
        maximum = star + u_max + v_max
        # Negative eta derivative of q is star*(U' + V')/total**2.
        upper = star*((M-1)*u_max + v_max)/minimum**2
        upper_sum += (scale*upper)//1 + 1
        if previous_min is None:
            first_lower = star*((M-2)*u_min + v_min)/maximum**2
        elif 2*right**1024*maximum*10**18 >= previous_min:
            raise AssertionError(('raw tail bound', r))
        previous_min = minimum
    # Tail probability < 2e-18. The score of any raw mass has
    # magnitude < 1e7 and each conditional slope has magnitude < 3000.
    margin = first_lower - Fraction(upper_sum, len(flags)*scale) - Fraction(1, 10**9)
    if margin <= 0:
        raise AssertionError('slope sign unresolved')
    print('Certified d(Q-P)/d eta >', margin//1, 'on the full interval.')


if __name__ == '__main__':
    check()
