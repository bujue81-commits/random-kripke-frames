"""Exhaust all partitions for small marked cycles, sharing work across J."""
import csv
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

from four_point_census import partitions
from marked_cycles import target


@lru_cache(None)
def check_structure(k,r,core,rows):
    # Pure mark blocks and cyclic core blocks reconstructed from the images.
    universe = set(range(len(rows)))
    universal = universe.intersection(*rows)
    small = set(core[:k])-universal-set(core[k:])
    groups = core[k:]
    large = universe-small
    assert large >= universal
    profiles = {frozenset(rows[i] & small) for i in universal if rows[i]>=large}
    assert len(profiles)==2**len(small)
    missing = {i: large-rows[i] for i in large}
    assert all(len(v)<=1 for v in missing.values())
    # Test the multigraph with loops and reciprocal pairs retained.
    cc = {i:i for i in large}
    forest = True
    for i,targets in missing.items():
        for j in targets:
            a,b = cc[i],cc[j]
            if a==b:
                forest=False
            cc = {v:(a if c==b else c) for v,c in cc.items()}
    if forest:
        assert any(i in universal for i in groups)
        return 'forest'
    assert len(small)<k and len(set(groups))==r
    assert large-universal==set(groups)
    assert all(rows[i]>=set(groups) for i in small)
    for i,g in enumerate(groups):
        assert rows[g]==large-{groups[(i+1)%r]}
        fillers = [v for v in universal if missing[v]=={g}]
        if i==r-1:
            assert not fillers
        else:
            assert len({frozenset(rows[v]&small) for v in fillers})==2**len(small)
    return 'cycle'


def enumerate_cases(k,r):
    markers = list(product(range(1<<k),repeat=k))
    base = target(markers[0],r)
    n = len(base)
    # All rows except the first k are independent of J.
    succ = [tuple(i for i in range(n) if mask >> i & 1) for mask in base[k:]]
    stats = [Counter() for _ in markers]
    universal_count = 0
    total = 0
    for f in partitions(n):
        total += 1
        size = max(f)+1
        if size == n:
            continue
        exterior = set(f[k+r:])
        if len(exterior)==size:
            # Every source row hits every block: the quotient is complete.
            universal_count += 1
            continue
        rows = [None]*size
        for label,cols in zip(f[k:],succ):
            image = frozenset(f[x] for x in cols)
            if rows[label] is not None and image != rows[label]:
                break
            rows[label] = image
        else:
            choices = [frozenset(f[k:]) | frozenset(f[i] for i in range(k) if bit >> i & 1)
                       for bit in range(1<<k)]
            for J,counts in zip(markers,stats):
                q = rows.copy()
                for label,mask in zip(f,J):
                    if q[label] is not None and q[label]!=choices[mask]:
                        break
                    q[label]=choices[mask]
                else:
                    counts[check_structure(k,r,tuple(f[:k+r]),tuple(q))]+=1
    assert total=={6:203,8:4140,10:115975,11:678570}[n]
    for J,c in zip(markers,stats):
        yield k,r,n,'/'.join(map(str,J)),total,universal_count,c['forest'],c['cycle']


def run():
    rows = []
    for k,r in [(1,2),(1,3),(1,4),(2,2)]:
        rows.extend(enumerate_cases(k,r))
    path = Path(__file__).parent/'results'/'marked_cycle_quotients.csv'
    with path.open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('k','r','vertices','marker_masks','partitions',
                         'all_blocks_contain_exterior','other_forest','cycle'))
        writer.writerows(rows)
    print('Labelled cases:',len(rows),'partition tests:',sum(row[4] for row in rows))
    print('Proper quotient partitions:',sum(sum(row[5:]) for row in rows))


if __name__=='__main__':
    run()
