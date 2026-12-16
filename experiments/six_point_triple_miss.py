"""D misses all three restricted labels. Check the six-point specialization."""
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
        mat = [list(map(int, row+'111')) for row in (a,b,c,'000','110','111')]
        yield canonical(mat), (a,b,c)


def recover(code):
    # The two unrestricted rows have miss patterns 000 and 110.
    for order in permutations(range(5)):
        a,b,c,d,e = [''.join(code[5*r+s] for s in order) for r in order]
        if (d == '00011' and e == '11011' and a[:2] in ('01','10')
                and b[:2] == '11' and a[3:] == b[3:] == c[3:] == '11'):
            yield a[:3],b[:3],c[:3]


def classify(a,b,c):
    if a[:2] == '10':
        return 'zero','ordered'
    if '0' in a[2]+b[2]+c[:2]:
        return 'zero','attachment'
    return 'one','self'


def check_bounds():
    for t in (.5,1):
        assert 3+2*log(2*t)+log(t)-4*t > .30
    assert .04*log(2)+.99*log(.75)<0
    # At c=1, the exponential prefactor cancels exactly.
    for a,b,d in product(range(1,12),repeat=3):
        assert 2**(a+d)*2**(-d)*2**(-a-b) == 2**(-b)
    # Extra groups can share old forced edges only in D x C or C x C.
    # Check the unperturbed bound by an exhaustive role count on small supports.
    for a in range(1,15):
        for r in range(a+1):
            for s in range(r+1):
                for f in range(r-s+1):
                    internal = (s+f)*s+f*(r-s-f)
                    for l,z in product(range(a+2), repeat=2):
                        shared = internal+l*(r+z)
                        assert 40*(a*(r+l+z)-shared+z) >= (r+l+z)*(a-s)


def run():
    check_bounds()
    pending = set((DATA/'six_point_after_joint_miss.txt').read_text().splitlines())
    initial = set((DATA/'six_point_open.txt').read_text().splitlines())
    with (DATA/'minimal_zero_through_five.csv').open() as f:
        minimal = {r['peripheral_bits'] for r in csv.DictReader(f)}
    with (DATA/'six_point_splits.csv').open() as f:
        splits = {r['peripheral_bits']:r['limit'] for r in csv.DictReader(f)}
    codes = dict(generate())
    assert len(codes)==64
    for key in pending | codes.keys():
        assert list(recover(key)) == ([codes[key]] if key in codes else [])
    rows = []
    for key,params in sorted(codes.items()):
        limit,rule = classify(*params)
        if key in pending:
            stage = 'new'
            assert not has_zero_image(key,minimal)
        elif key in initial:
            stage = 'splits'
            assert splits[key] == limit == 'zero'
        else:
            stage = 'earlier'
            assert limit == 'zero' and has_zero_image(key,minimal)
        rows.append((key,*params,limit,rule,stage))
    counts = Counter((r[-3],r[-1]) for r in rows)
    assert counts == {('zero','new'):22, ('one','new'):2,
                      ('zero','earlier'):24, ('zero','splits'):16}
    rest = sorted(pending-codes.keys())
    assert len(rest)==366
    assert Counter(sum('0' in k[i::5] for i in range(5)) for k in rest)=={3:109,4:257}
    with (DATA/'six_point_triple_miss.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('code','A','B','C','limit','rule','stage'))
        writer.writerows(rows)
    (DATA/'six_point_after_triple_miss.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts,'remaining',len(rest))


if __name__=='__main__':
    run()
