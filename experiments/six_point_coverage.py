"""Minimal vanishing targets up to five points and six-point coverage.
Run with Python 3.11+ and numpy. Each code is a row-major adjacency matrix.
"""
import csv
from collections import Counter
from itertools import permutations
from math import factorial, gcd
from pathlib import Path
import numpy as np
from four_point_census import partitions
from manuscript_census_crosscheck import ZERO3, POSITIVE4
from five_point_census import (classify, blocked_witness, local_permutation,
                               three_label_balance, reciprocal_auxiliary, signature_reserve)

DATA = Path(__file__).parent/'results'


def relabel(values, p, offset=0):
    # Offset is the position of the low bit of this chunk.
    r = len(p)
    out = np.zeros_like(values)
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            src = r*r-1-a*r-b-offset
            if src >= 0:
                out |= ((values >> src) & 1) << (r*r-1-i*r-j)
    return out


def burnside(r):
    fixed = 0
    for p in permutations(range(r)):
        unused = set(range(r))
        lengths = []
        while unused:
            v = next(iter(unused))
            length = 0
            while v in unused:
                unused.remove(v)
                length += 1
                v = p[v]
            lengths.append(length)
        fixed += 1 << sum(gcd(a,b) for a in lengths for b in lengths)
    return fixed//factorial(r)


def representatives(r):
    half = r*r//2
    lo = np.arange(1 << half, dtype=np.uint32)
    hi = np.arange(1 << (r*r-half), dtype=np.uint32)
    tables = [(relabel(lo,p), relabel(hi,p,half)) for p in permutations(range(r))]
    parts = []
    for i in range(0, 1 << (r*r), 1 << 20):
        ids = np.arange(i,min(i+(1 << 20),1 << (r*r)),dtype=np.uint32)
        for low,high in tables[1:]:
            ids = ids[ids <= (low[ids & (len(lo)-1)] | high[ids >> half])]
        parts.append(ids)
    ids = np.concatenate(parts)
    stabilizers = sum((ids == (a[ids & (len(lo)-1)] | b[ids >> half])).astype(np.int32)
                      for a,b in tables)
    assert np.all(factorial(r)%stabilizers == 0)
    weights = factorial(r)//stabilizers
    assert len(ids) == burnside(r)
    assert weights.sum() == 1 << (r*r)
    return ids, weights


def decode(num,r):
    bits = format(int(num),f'0{r*r}b')
    return [[1]*(r+1)]+[[1,*map(int,bits[i:i+r])] for i in range(0,r*r,r)]


def quotients(ids, r, basis):
    rows = [np.full(len(ids), (1<<r)-1, dtype=np.uint32)]
    rows.extend((ids >> (r*i)) & ((1<<r)-1) for i in reversed(range(r)))
    sizes = np.zeros(len(ids),dtype=np.uint8)
    for f in sorted(partitions(r+1), key=max):
        s = max(f)
        if not 0 < s < r:
            continue
        cols = [sum(1 << (r-j) for j in range(1,r+1) if f[j]==b) for b in range(1,s+1)]
        proj = np.array([sum((1 << (s-1-i)) for i,C in enumerate(cols) if C & row)
                         for row in range(1<<r)],dtype=np.uint32)
        good = sizes==0
        src = []
        for label,row in zip(f,rows):
            if label == len(src):
                src.append(proj[row])
            else:
                good &= src[label]==proj[row]
        key = sum(row << (s*(s-i)) for i,row in enumerate(src[1:],1))
        sizes[good & basis[s][key]] = s+1
    return sizes


def direct(mat):
    rows = [sum((1-x)<<j for j,x in enumerate(row[1:])) for row in mat[1:]]
    if any(classify(rows)):
        return 'density'
    if (blocked_witness(mat) or local_permutation(mat, True) or
            three_label_balance(mat) or reciprocal_auxiliary(mat)):
        return 'other obstruction'
    if signature_reserve(mat, True):
        return 'forest'
    return 'open'


def run():
    with (DATA/'five_point_fair.csv').open() as f:
        ref = {row['peripheral_bits']:row['limit'] for row in csv.DictReader(f)}
    basis = {}
    minimal = []
    for r in range(1,6):
        ids, weights = representatives(r)
        sizes = quotients(ids,r,basis)
        print('order',r+1,'classes',len(ids),'smallest zero quotient',Counter(map(int,sizes)),flush=True)
        if r==5:
            break
        codes = [format(int(i),f'0{r*r}b') for i in ids]
        zero = np.array([key=='0' or key in ZERO3 or (r==3 and key not in POSITIVE4)
                         or ref.get(key)=='zero' for key in codes])
        assert np.all(zero[sizes>0])
        small = ids[zero & (sizes==0)]
        minimal.extend((r+1,format(int(i),f'0{r*r}b')) for i in small)
        basis[r] = np.zeros(1 << (r*r),dtype=bool)
        for p in permutations(range(r)):
            basis[r][relabel(small,p)] = True
        assert [None,1,2,22,408][r] == len(small)
    assert len(ids)==291968
    assert Counter(map(int,sizes)) == {0:32081,2:108154,3:61028,4:59403,5:31302}
    counts = Counter()
    open_codes = []
    for i in np.flatnonzero(sizes==0):
        tag = direct(decode(ids[i],5))
        counts[tag]+=1
        if tag=='open':
            open_codes.append(format(int(ids[i]),'025b'))
    print('without smaller obstruction', counts,flush=True)
    assert counts == {'density':30997,'open':594,'forest':454,'other obstruction':36}
    with (DATA/'minimal_zero_through_five.csv').open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows([('order','peripheral_bits'),*minimal])
    (DATA/'six_point_open.txt').write_text(''.join(c+'\n' for c in open_codes),encoding='ascii')


if __name__ == '__main__':
    run()
