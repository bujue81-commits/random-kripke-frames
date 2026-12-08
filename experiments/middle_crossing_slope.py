"""Certify opposite derivative signs on the middle and upper intervals."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def check_interval(flags, left, right, increasing_difference):
    loop = Fraction(1, 10**8)
    scale = 10**10
    slope_sum = 0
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
        lower = star*((M-2)*u_min + v_min)/maximum**2
        if increasing_difference:
            slope_sum += (scale*upper)//1 + 1
        else:
            slope_sum += (scale*lower)//1
        if previous_min is None:
            first_lower, first_upper = lower, upper
        elif 2*right**1024*maximum*10**18 >= previous_min:
            raise AssertionError(('raw tail bound', r))
        previous_min = minimum
    # Tail probability < 2e-18. The score of any raw mass has
    # magnitude < 1e7 and each conditional slope has magnitude < 3000.
    mean_bound = Fraction(slope_sum, len(flags)*scale)
    margin = first_lower - mean_bound if increasing_difference else mean_bound - first_upper
    margin -= Fraction(1, 10**9)
    if margin <= 0:
        raise AssertionError('slope sign unresolved')
    sign = '+' if increasing_difference else '-'
    print(f'z in [{float(left):.5f}, {float(right):.5f}]: '
          f'd(Q-P)/d eta has sign {sign}, magnitude > {(1000*margin)//1}/1000')


def check():
    flags = exact_budget_flags(1024, 2048, 10, surplus)
    check_interval(flags, Fraction(49611, 100000), Fraction(49612, 100000), True)
    check_interval(flags, Fraction(49742, 100000), Fraction(49743, 100000), False)


if __name__ == '__main__':
    check()
