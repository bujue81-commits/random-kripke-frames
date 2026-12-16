"""Marked row controls a third restricted column, fair model."""
from pathlib import Path
import csv
import math
from itertools import permutations
from collections import Counter

DATA = Path(__file__).parent / 'results'


def cases():
    for k in (DATA/'six_point_after_two_columns.txt').read_text().split():
        a=[i for i in range(5) if '0' in k[i::5]]
        if len(a)!=3:continue
        for b in permutations(a):
            p=[''.join(k[5*i+j] for j in b) for i in list(b)+[i for i in range(5) if i not in b]]
            yield k,b,*p[:3],sorted(p[3:])


def run():
    pending = set((DATA/'six_point_after_two_columns.txt').read_text().splitlines())
    rows = {}
    for k,b,x,y,z,t in cases():
        if (x in ('001','011') and y in ('100','110') and z in ('001','011')
                and t[0] in ('001','011') and t[1]=='101'):
            rule = 'same' if z==t[0] else 'different'
            assert k not in rows
            rows[k] = (k,rule,*b,x,y,z,*t)
    counts = Counter(r[1] for r in rows.values())
    assert counts == {'same':6,'different':8}
    for a in (1.05,2.1):
        rate = 1+math.log(2*a)-a+1.01*(1+math.log(a/2.02))
        assert rate > 1.04
        print(a,rate)
    with (DATA/'six_point_marked_third.csv').open('w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(('code','rule','a','b','c','A','B','C','D','E'))
        w.writerows(rows[k] for k in sorted(rows))
    rest = sorted(pending-rows.keys())
    assert len(rest)==491
    (DATA/'six_point_after_marked_third.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts,len(rest))


if __name__=='__main__':
    run()
