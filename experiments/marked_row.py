"""Finite checks of the marked-row argument, not a proof of its limit."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, log

from five_point_census import forced_patterns


def check_counts():
    n = 4
    for s in (2, 3):
        mask = (1 << s)-1
        counts = [0]*(n-s+1)
        for bits in range(1 << (n*n)):
            rows = [(bits >> (i*n)) & mask for i in range(n)]
            if not rows[0] & 1 or rows[0] == 1 or any(rows[1:s]):
                continue
            if 1 not in rows[s:]:
                counts[rows[s:].count(0)] += 1
        q = F(1, 2**s)
        p0 = q**(s-1)*(1-2*q)/2
        for m, count in enumerate(counts):
            w = comb(n-s, m)*q**m*(1-2*q)**(n-s-m)
            assert F(count, 2**(n*n)) == p0*w


def weight(row, mask, mark, z):
    hit = row & mask
    return z if not hit else int(hit != mark)


def check_pairs():
    for s in range(2, 6):
        for j in range(s):
            size = 2**(2*s-j)
            left = 2**s-1
            right = left << (s-j)
            for x in range(s):
                for y in range(s-j, 2*s-j):
                    for z in (F(3, 4), F(3, 2)):
                        g = 1+(z-2)/2**s
                        joint = sum(weight(row, left, 1 << x, z) *
                                    weight(row, right, 1 << y, z)
                                    for row in range(size))/F(size)
                        assert abs(joint-g*g) <= F(8, size)
                        if not j:
                            assert joint == g*g


if __name__ == '__main__':
    assert forced_patterns()['0011111100111011'] == 'marked row one'
    for a in (0.7, 1.4):
        rate = 1+log(2*a)-2*a+1.01*(1+log(a/1.01))
        assert rate > 0.56
        print('endpoint', a, 'rate', rate)
    check_counts()
    check_pairs()
    print('four-vertex counts and joint weights through size 5 passed')
