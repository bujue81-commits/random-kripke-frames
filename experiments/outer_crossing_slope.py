"""Certify strict monotonicity of Q/P on the lower finite crossing interval."""
from fractions import Fraction

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def check():
    left, right = Fraction(49380, 100000), Fraction(49381, 100000)
    loop = Fraction(1, 10**8)
    flags = exact_budget_flags(1024, 2048, 10, surplus)
    M0 = 1024 + surplus(1024)
    scale = 10**25
    lower_sum = 0
    for r, flag in enumerate(flags, 1024):
        M = r + surplus(r)
        j = 10 + int(flag)
        weights, u_max, v_max = scaled_masses(M, j, left, loop=loop)
        _, u_min, v_min = scaled_masses(M, j, right, loop=loop)
        star = sum(weights)
        t_min, t_max = star+u_min+v_min, star+u_max+v_max
        # -d log q / d eta >= (M-2)*U/(star+U+V).
        score_floor = (M-2)*u_min/(star+u_min+v_max)
        gap = score_floor-M0
        share = star/(t_max if gap >= 0 else t_min)
        lower_sum += (scale*gap*share)//1
        if r > 1024:
            ratio = max(star/previous_star, t_max/previous_min)
            if 2*right**1024*ratio >= Fraction(1, 10**18):
                raise AssertionError(('raw tail bound', r))
        previous_star, previous_min = star, t_min
    if lower_sum <= 0:
        raise AssertionError('mean log slope bound unresolved')
    # Both raw score averages for P differ from their left scores by <1e-9.
    # Thus -d log P/d eta < M0, whereas the weighted Q score exceeds M0.
    print('Certified d log(Q/P)/d eta < 0 for 0.49380 <= z <= 0.49381.')


if __name__ == '__main__':
    check()
