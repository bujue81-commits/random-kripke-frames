"""Cross-check the quotient sieve and missing-cycle examples (Python 3.11+, NumPy)."""
from collections import Counter
from math import exp, log, log1p, lgamma, pi
from itertools import permutations, product
import csv
import numpy as np
from six_point_coverage import DATA, representatives, decode, direct
from four_point_census import partitions, quotient
from five_point_census import canonical
from manuscript_census_crosscheck import POSITIVE4, ZERO3


def check_cycles():
    minimal = {r['peripheral_bits'] for r in csv.DictReader(
        (DATA/'minimal_zero_through_five.csv').read_text().splitlines())}
    for r in range(1,9):
        rows = [[1]*(r+1) for _ in range(r+1)]
        for i in range(r):
            rows[i+1][(i+1)%r+1] = 0
        if r <= 4:
            assert canonical(rows) in minimal
        for f in partitions(r+1):
            if max(f)==r:
                continue
            image = quotient(rows,f)
            assert image is None or all(len(x)==len(image) for x in image)
    # Scaled first moment, including all required hits. No probability simulation.
    for r,p in product((1,2,5,8),(.3,.5,.7)):
        for k in (32,64,128):
            q = (1-p)**k
            n = round(k/q)
            c = n-r*k
            value = (sum(log((n-i)*q) for i in range(r*k))-r*lgamma(k+1)
                     +r*(n-k)*log1p(-q)+n*log1p(-(1-p)**c))
            ratio = exp(value+r/2*log(2*pi*k))
        assert abs(ratio-1) < .006, (r,p,ratio)
    print('Cycle quotients through order 9 and scaled first moments passed.')


def check_sieve():
    # Use all vanishing targets, not just minimal ones. Compute row images by
    # OR-ing destination indicators for individual present arrows.
    ref = {r['peripheral_bits']:r['limit'] for r in csv.DictReader(
        (DATA/'five_point_fair.csv').read_text().splitlines())}
    ids,_ = representatives(5)
    rows = [(ids >> (5*i)) & 31 for i in reversed(range(5))]
    smallest = np.zeros(len(ids),dtype=np.uint8)
    for k in range(1,5):
        zero = np.zeros(1 << (k*k),dtype=bool)
        for j in range(len(zero)):
            key = canonical(decode(j,k))
            zero[j] = key=='0' or key in ZERO3 or (k==3 and key not in POSITIVE4) or ref.get(key)=='zero'
        for f in product(range(k+1),repeat=5):
            if sorted(set(f)-{0},key=f.index) != list(range(1,k+1)):
                continue
            proj = np.zeros(32,dtype=np.uint32)
            for j,t in enumerate(f):
                if t:
                    proj[(np.arange(32) & (16>>j))!=0] |= 1 << (k-t)
            active = np.flatnonzero(smallest==0)
            for j,t in enumerate(f):
                if t==0 or f.index(t)!=j:
                    x = proj[rows[j][active]]
                    y = proj[rows[f.index(t)][active]] if t else (1<<k)-1
                    active = active[x==y]
            code = np.zeros(len(active),dtype=np.uint32)
            for t in range(1,k+1):
                code = (code << k) | proj[rows[f.index(t)][active]]
            smallest[active[zero[code]]] = k+1
    assert Counter(map(int,smallest)) == {0:32081,2:108154,3:61028,4:59403,5:31302}
    pending = [format(int(i),'025b') for i in ids[smallest==0] if direct(decode(i,5))=='open']
    assert pending == (DATA/'six_point_open.txt').read_text().splitlines()
    print('All-zero quotient sieve agrees on counts and residual list.')


if __name__ == '__main__':
    check_cycles()
    check_sieve()
