"""Certificates for the last two restricted columns, fair model."""
from itertools import permutations
from collections import Counter
from pathlib import Path
import csv
import math

DATA = Path(__file__).parent / 'results'


def certificates(k):
    cols = [i for i in range(5) if '0' in k[i::5]]
    if len(cols) != 2:
        return
    for a,b in permutations(cols):
        def pattern(i):
            return k[5*i+a]+k[5*i+b]
        other = sorted(pattern(i) for i in range(5) if i not in cols)
        u,v = pattern(a),pattern(b)
        rule = None
        if u[0]=='0' and v[0]=='1' and '10' in other:
            for special in ('00','01'):
                if 1 <= other.count(special) <= 2 and set(other)=={special,'10'}:
                    rule = 'marked'
        if (u,v)==('01','10') and other==['01','01','10']:
            rule = 'parallel'
        if (u,v)==('01','01') and other==['10']*3:
            rule = 'two-stage'
        if rule:
            yield (k,rule,a,b,u,v,*other)


def run():
    for m,upper in [(1.01,1.4),(2.02,2.2)]:
        for a in (upper/2,upper):
            rate = 1+math.log(2*a)-2*a+m*(1+math.log(a/m))
            print(m,a,rate)
            assert rate > .27
    pending = (DATA/'six_point_after_centres.txt').read_text().splitlines()
    rows, rest = [], []
    for k in pending:
        if sum('0' in k[i::5] for i in range(5)) == 2:
            rows.append(next(certificates(k)))
        else:
            rest.append(k)
    counts = Counter(row[1] for row in rows)
    assert counts == {'marked':10,'parallel':1,'two-stage':1}
    assert len(rest)==505 and all(sum('0' in k[i::5] for i in range(5))>=3 for k in rest)
    with (DATA/'six_point_two_columns.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('code','rule','A_index','B_index','A','B','other1','other2','other3'))
        w.writerows(rows)
    (DATA/'six_point_after_two_columns.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts,len(rest))


if __name__=='__main__':
    run()
