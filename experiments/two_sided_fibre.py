"""Finite diagnostics for the two-sided independent-set argument."""
from collections import Counter
from fractions import Fraction
from math import comb, log

from five_point_census import forced_patterns


def check_block(k):
    counts = Counter()
    mask = (1 << k)-1
    for bits in range(1 << (k*k)):
        rows = [(bits >> (i*k)) & mask for i in range(k)]
        empty_cols = sum(not any(row & (1 << j) for row in rows) for j in range(k))
        counts[rows.count(0), empty_cols] += 1
    total = 1 << (k*k)
    for z in range(k+1):
        expected = comb(k, z)*mask**(k-z)
        assert sum(counts[z, j] for j in range(k+1)) == expected
        assert sum(counts[j, z] for j in range(k+1)) == expected
    moment = Fraction(sum(c*4**(i+j) for (i, j), c in counts.items()), total)
    # Two independent blocks, each with dependent row and column counts.
    assert moment**2 <= (1+Fraction(255, 2**k))**k
    assert counts[0, 0]*total != mask**(2*k)


if __name__ == '__main__':
    assert forced_patterns()['0011111101111101'] == 'two sided one'
    for a in (0.5, 1):
        rate = sum(a-x+x*log(x/a) for x in (0.75, 1.01))
        assert rate < 0.255
        print('endpoint', a, 'rate', rate)
    assert 1-log(2) > 0.30 and 0.52 < 0.30+log(2)/2
    for k in range(1, 5):
        check_block(k)
    print('all binary square blocks through order 4 passed')
