"""Exact fourth-and-higher deletion budgets along h=floor((2 log 2 - 1)r)."""
from fractions import Fraction

from spoke_cutoff_hierarchy import permits


def surplus(r):
    # log(2) = 2 atanh(1/3); certify the floor with a geometric tail.
    power = Fraction(1, 3)
    partial = Fraction(0)
    j = 0
    while True:
        partial += power / (2*j + 1)
        power /= 9
        j += 1
        lower = r * (4*partial - 1)
        upper = lower + 4*r*power*Fraction(9, 8)/(2*j + 1)
        if lower // 1 == upper // 1:
            return lower // 1


def census(last=2048):
    row = [1] + [0] * surplus(last)
    bands = {}
    for r in range(1, last + 1):
        for v in range(1, len(row)):
            row[v] += r * row[v-1]
        if r < 3:
            continue
        h = surplus(r)
        lo, hi = 1, h + 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if permits(row, r, h, mid):
                lo = mid
            else:
                hi = mid
        m = r.bit_length() - 1
        if lo != m + 1:
            bands.setdefault(m, []).append((r, m + 1 - lo))
        if r == 2**m:
            print(f'r={r}, h={h}, budget={lo}, baseline={m+1}')
    for m, misses in bands.items():
        print(f'm={m}, count={len(misses)}, first={misses[0][0]}, '
              f'last={misses[-1][0]}, deficits={sorted({d for _, d in misses})}')


if __name__ == '__main__':
    census()
