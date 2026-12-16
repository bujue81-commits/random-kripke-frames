"""Classify the 64 targets with D missing A and B, E missing C."""
import csv
from collections import Counter
from itertools import permutations, product
from math import log

from six_point_chain import DATA, has_zero_image
from six_point_splits import canonical


def generate():
    for mode,i,j,u,v,h in product('01', repeat=6):
        a = ('01' if mode == '0' else '10') + i
        b, c = '11'+j, u+v+h
        mat = [list(map(int, row+'111')) for row in (a,b,c,'001','110','111')]
        yield canonical(mat), (a,b,c)


def recover(code):
    for order in permutations(range(5)):
        a,b,c,d,e = [''.join(code[5*r+s] for s in order) for r in order]
        if (d == '00111' and e == '11011' and a[:2] in ('01','10')
                and b[:2] == '11' and a[3:] == b[3:] == c[3:] == '11'):
            yield a[:3],b[:3],c[:3]


def classify(a,b,c):
    m = (a[2]+b[2]+c[:2]).count('0')
    if m >= 2:
        return 'zero','two-blocks'
    if a[0] == '0':
        return 'one','self'
    if c[:2] == '11':
        return 'zero','triangle'
    if c[2] == '0':
        return 'zero','no-loop'
    return 'one','ordered'


def check_bounds():
    for t in (.5,1):
        assert 3+2*log(2*t)+log(t)-4*t > .30
    for t in (.7,1.4):
        assert 1+log(.48)+2*(1+log(t)-t) > .13
    assert .06*log(2)+.99*log(.75)<0
    # Relaxed common-zero count for the self case, sizes within 10% of a.
    for a in range(1,28):
        for r in range(a+1):
            for s in range(r+1):
                for f in range(r-s+1):
                    assert 4*((s+f)*s+(r-s-f)*f) <= 4*r*a-r*(a-s)
            for l,w in product(range(a+2), range(11*a//10+1)):
                for s in (0,r):
                    # Each term is affine in s for fixed r,l,w.
                    assert 10*(r*(a-s)+4*l*(a-r)+4*w*(a+1-l)) >= (r+l+w)*(a-s)


def check_ordered_overlap():
    # Cells count vertices by their roles in the first and second order D,A,B.
    # With up to eight shared vertices, compute the common edges directly.
    from itertools import combinations_with_replacement
    roles = list(product(range(3),repeat=2))
    for size in range(1,9):
        for points in combinations_with_replacement(roles,size):
            shared = difference = 0
            for i,j in points:
                old = new = 0
                for k,l in points:
                    shared += i<k and j<l
                    old += i<k
                    new += j<l
                difference += abs(old-new)
            assert 6*shared+3*difference <= 2*size**2


def run():
    check_bounds()
    check_ordered_overlap()
    pending = set((DATA/'six_point_after_fork.txt').read_text().splitlines())
    initial = set((DATA/'six_point_open.txt').read_text().splitlines())
    with (DATA/'minimal_zero_through_five.csv').open() as f:
        minimal = {r['peripheral_bits'] for r in csv.DictReader(f)}
    codes = dict(generate())
    assert len(codes) == 64
    rows = []
    for key in pending | codes.keys():
        assert list(recover(key)) == ([codes[key]] if key in codes else [])
    for key, params in sorted(codes.items()):
        limit, rule = classify(*params)
        if key in pending:
            assert not has_zero_image(key, minimal)
        else:
            assert key not in initial and limit == 'zero' and has_zero_image(key,minimal)
        rows.append((key,*params,limit,rule,'new' if key in pending else 'earlier'))
    counts = Counter(row[-3:] for row in rows)
    assert Counter((r[-3],r[-1]) for r in rows) == {
        ('zero','new'):32, ('zero','earlier'):20, ('one','new'):12}
    rest = sorted(pending-codes.keys())
    assert len(rest)==390
    assert Counter(sum('0' in k[i::5] for i in range(5)) for k in rest)=={3:133,4:257}
    with (DATA/'six_point_joint_miss.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('code','A','B','C','limit','rule','stage'))
        writer.writerows(rows)
    (DATA/'six_point_after_joint_miss.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts,'remaining',len(rest))


if __name__=='__main__':
    run()
