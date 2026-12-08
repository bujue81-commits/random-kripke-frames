"""Exact census of fourth-spoke rounding. Run with --labels R for one threshold."""

import argparse
from collections import Counter
from fractions import Fraction
from math import prod

from spoke_cutoff_hierarchy import diagonal, permits, surjections
from third_spoke_cutoff import bound_ratio


def baseline(r):
    """Ceiling of B = q²/2 + q/3 + 9/4, q³=r, using only integers."""
    def at_least_B(h):
        # B <= h iff 6q+2 <= sqrt(72h-158). Cube and isolate the radical.
        a = 72 * h - 158
        return a >= 4 and (216 * r + 6 * a + 8)**2 <= a * (a + 12)**2

    lo, hi = 2, 4
    while not at_least_B(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if at_least_B(mid):
            hi = mid
        else:
            lo = mid
    return hi


def floor_cuberoot(n):
    root = 1 << ((n.bit_length() + 2) // 3)
    while True:
        step = (2 * root + n // (root * root)) // 3
        if step >= root:
            return root
        root = step


def corrected_ceilings(r):
    # With q³=r both corrections become positive-coefficient polynomials in q.
    # For a noncube q has degree three, so neither quadratic can equal an integer.
    bits = 12
    while True:
        scale = 1 << bits
        radicand = r * scale**3
        lo = floor_cuberoot(radicand)
        hi = lo if lo**3 == radicand else lo + 1
        den = 180 * r * scale**2
        ceilings = []
        for second_term in (0, 130):
            def ceiling(y):
                num = ((90 * r + 6) * y**2 + (60 * r + second_term) * y * scale
                       + 405 * r * scale**2)
                return -(-num // den)
            low = ceiling(lo)
            if low != ceiling(hi):
                break
            ceilings.append(low)
        if len(ceilings) == 2:
            return ceilings
        bits *= 2


def first_in_row(row, r):
    """Find the first passing h; the table's last h must pass."""
    lo, hi = 3, len(row)
    if not permits(row, r, hi, 4):
        raise ValueError('The row ends before the first passing h')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if permits(row, r, mid, 4):
            hi = mid
        else:
            lo = mid
    return hi


def by_bounds(r, h):
    if h < 4:
        return False
    v = h - 1
    if h < 6 or 2 * (v - 1) >= r + 1:
        return None
    labels = Fraction(r)
    target = Fraction(8 * r * v * (v - 1) * (v - 2), (r + 1)**3)
    lower = prod(bound_ratio(v - i, labels, labels, False) for i in range(3))
    if target < lower:
        return False
    upper = prod(bound_ratio(v - i, labels, labels, True) for i in range(3))
    if target >= upper:
        return True
    return None


def single_threshold(r):
    candidate = corrected_ceilings(r)[-1]
    if by_bounds(r, candidate) is True and by_bounds(r, candidate - 1) is False:
        return candidate
    cap = candidate + 1
    row = diagonal(r, cap - 1)
    while not permits(row, r, cap, 4):
        cap *= 2
        row = diagonal(r, cap - 1)
    return first_in_row(row, r)


def census(maximum):
    cap = baseline(maximum) + 2
    row = [1] + [0] * (cap - 1)
    errors = [Counter() for _ in range(3)]
    first_examples = []
    for r in range(1, maximum + 1):
        for v in range(1, len(row)):
            row[v] += r * row[v - 1]
        if r < 3:
            continue
        # The initial cap is only a sizing hint. Extend if the exact test fails.
        while not permits(row, r, len(row), 4):
            row = diagonal(r, 2 * len(row) - 1)
        actual = first_in_row(row, r)
        predictions = [baseline(r), *corrected_ceilings(r)]
        for counts, pred in zip(errors, predictions):
            counts[actual - pred] += 1
        if actual != predictions[0] and len(first_examples) < 10:
            first_examples.append((r, predictions[0], actual))
        if r <= 25:
            for h in (actual - 1, actual):
                direct = r**4 * surjections(r + h - 4, r) >= surjections(r + h - 1, r)
                if direct != (h == actual):
                    raise AssertionError((r, h))
    print(f'Integer census r=3..{maximum}; errors are actual minus predicted h.')
    for label, counts in zip(('B', 'B+1/(30q)', 'B+1/(30q)+13/(18q^2)'), errors):
        print(label, sorted(counts.items()))
    print('First baseline exceptions (r, predicted h, actual h):', first_examples)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--labels', type=int, help='compute one exact threshold')
    group.add_argument('--through', type=int, help='census through this label count (default 12000)')
    args = parser.parse_args()
    if any(n is not None and n < 3 for n in (args.labels, args.through)):
        parser.error('label counts start at 3')
    if args.labels is None:
        census(args.through or 12000)
    else:
        r = args.labels
        h = single_threshold(r)
        print(f'r={r}, ceil(B)={baseline(r)}, corrected ceilings={corrected_ceilings(r)}, '
              f'exact h={h}, first n={r + 1 + h}')
