"""Finite census for k=5,6,7. All decisions use integer arithmetic."""
from collections import Counter
from math import lcm

from spoke_cutoff_hierarchy import permits


def baseline(r, k):
    degree = k - 1
    denom = lcm(*range(2, k + 1))
    # Enclose r^(1/degree) between adjacent fixed-point numbers.
    scale = 1 << 36
    target = r * scale**degree
    lo, hi = 0, scale
    while hi**degree < target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree < target:
            lo = mid
        else:
            hi = mid
    if hi**degree == target:
        lo = hi

    def ceiling(t):
        unit = denom * scale**(degree - 1)
        numerator = k * unit // 2
        for j in range(1, degree + 1):
            numerator += (denom // (j + 1)) * t**(degree - j) * scale**(j - 1)
        return -(-numerator // unit)

    lower, upper = ceiling(lo), ceiling(hi)
    if lower != upper:
        raise ArithmeticError((r, k, 'increase precision'))
    return upper


def census(limit=4096):
    ks = (5, 6, 7)
    cap = max(baseline(limit, k) for k in ks) + 8
    row = [1] + [0] * (cap - 1)
    counts = {k: Counter() for k in ks}
    examples = {}
    for r in range(1, limit + 1):
        for v in range(1, cap):
            row[v] += r * row[v - 1]
        if r < 3:
            continue
        for k in ks:
            lo, hi = k - 1, cap
            if not permits(row, r, hi, k):
                raise ArithmeticError((r, k, 'increase table size'))
            while hi - lo > 1:
                mid = (hi + lo) // 2
                if permits(row, r, mid, k):
                    hi = mid
                else:
                    lo = mid
            error = hi - baseline(r, k)
            counts[k][error] += 1
            examples.setdefault((k, error), (r, hi))
    for k in ks:
        print(k, sorted(counts[k].items()), 'first examples (error, r, h):',
              [(d, *examples[k, d]) for d in sorted(counts[k]) if d])


if __name__ == '__main__':
    census()
