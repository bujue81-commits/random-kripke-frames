"""Exact counts of completed high-budget runs and a finite rotation check."""
from collections import Counter
from itertools import groupby
from math import gcd

from linear_surplus_budget import surplus
from spoke_cutoff_hierarchy import permits


def check_rotations():
    tested = 0
    for d in range(2, 31):
        for step in range(1, d):
            if gcd(step, d) != 1:
                continue
            lengths = Counter()
            for top in range(d):
                for start in range(top + 1, d):
                    phase = (start + step) % d
                    length = 0
                    while phase <= top:
                        length += 1
                        phase = (phase + step) % d
                    lengths[length] += 1
            offsets = []
            for k in range(1, d + 1):
                offsets.append(k * step % d)
                expected = min(offsets) * (d - max(offsets))
                actual = sum(count for length, count in lengths.items() if length >= k)
                if actual != expected:
                    raise AssertionError((d, step, k, actual, expected))
                tested += 1
    print(f'{tested} rational rotation tail counts passed.')


def check_stirling_bands():
    row = [1] + [0] * surplus(2047)
    for r in range(1, 2048):
        for w in range(1, len(row)):
            row[w] += r * row[w-1]
        if r < 64:
            continue
        m = r.bit_length() - 1
        if r == 2**m:
            high = []
        h = surplus(r)
        if not permits(row, r, h, m) or permits(row, r, h, m + 2):
            raise AssertionError((r, h, m))
        high.append(permits(row, r, h, m + 1))
        if r == 2**(m + 1) - 1:
            groups = [(flag, sum(1 for _ in rows)) for flag, rows in groupby(high)]
            lengths = [length for flag, length in groups[1:-1] if flag]
            print(f'm={m}, completed high run lengths={lengths}')


if __name__ == '__main__':
    check_rotations()
    check_stirling_bands()
