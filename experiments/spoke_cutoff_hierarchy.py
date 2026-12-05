"""Exact checks for the deletion thresholds and the fourth-spoke cube theorem."""

from fractions import Fraction
from math import comb, prod

from third_spoke_cutoff import RationalPolynomial, bound_ratio, positive_on_half_line


def diagonal(r, last):
    """Return a[v] = S(r+v, r) up to the requested excess."""
    row = [1] + [0] * last
    for colors in range(1, r + 1):
        for v in range(1, len(row)):
            row[v] += colors * row[v - 1]
    return row


def permits(row, r, h, k):
    return h >= k and r**k * row[h - k] >= row[h - 1]


def surjections(points, colors):
    if points < 0:
        return 0
    return sum((-1)**j * comb(colors, j) * (colors - j)**points
               for j in range(colors + 1))


def check_counting_identity():
    count = 0
    for r in range(3, 13):
        row = diagonal(r, 11)
        for h in range(1, 13):
            target = surjections(r + h - 1, r)
            for k in range(3, 8):
                exact = r**k * surjections(r + h - k, r) >= target
                if permits(row, r, h, k) != exact:
                    raise AssertionError((r, h, k))
                count += 1
    print(f'{count} deletion tests agree with direct inclusion-exclusion.')


def cube_prediction(q):
    return (6 * q**2 + 4 * q + 27 + 11) // 12


def check_cube_thresholds():
    for q in range(2, 12):
        r = q**3
        first = 6 if q == 2 else cube_prediction(q)
        row = diagonal(r, first - 1)
        if permits(row, r, first - 1, 4) or not permits(row, r, first, 4):
            raise AssertionError((q, first))
    print('Checked exact thresholds for all ten cube roots from 2 to 11.')

    for base in range(12, 18):
        # q = base + 6t leaves the ceiling's fractional part unchanged.
        q = RationalPolynomial((base, 6))
        r = q * q * q
        h = RationalPolynomial((cube_prediction(base), 6 * base + 2, 18))
        for offset, upper in ((-1, False), (0, True)):
            v = h + offset - 1
            positive_on_half_line(r + 1 - 2 * (v - 1))
            left = 8 * r * v * (v - 1) * (v - 2)
            right = (r + 1) * (r + 1) * (r + 1)
            right *= prod(bound_ratio(v - i, r, r, upper) for i in range(3))
            positive_on_half_line(left - right if upper else right - left)
    print('All 12 polynomial sign certificates passed for every integer cube root >= 12.')


def fixed_label_example():
    r = 256
    row = diagonal(r, 90)
    for k, expected_h in ((3, 10), (4, 25), (5, 42), (6, 58)):
        if permits(row, r, expected_h - 1, k) or not permits(row, r, expected_h, k):
            raise AssertionError((r, expected_h, k))
        print(f'r={r}, deleted={k}, first h={expected_h}, first n={r + 1 + expected_h}')

    # Exact rescaled masses from DENSE_LEAF_TAIL_ZH.md for this fixed law.
    for n in (281, 282):
        m = n - 1
        h = m - r
        k = max(j for j in range(1, h + 1) if permits(row, r, h, j))
        star = 2 * sum(comb(m, j) * 2**j for j in range(k + 1))
        double_center = 17 * m
        leaf_pair = 24 * comb(m, 2)
        share = Fraction(leaf_pair, star + double_center + leaf_pair)
        print(f'n={n}, budget={k}, special-pair share={float(share):.9f}')


if __name__ == '__main__':
    check_counting_identity()
    check_cube_thresholds()
    fixed_label_example()
