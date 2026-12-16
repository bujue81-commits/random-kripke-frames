"""Switch D -> B on in the chain family. Fair model with loops."""
from collections import Counter, defaultdict
import csv
from itertools import permutations, product
from math import log

from six_point_chain import DATA, has_zero_image
from six_point_splits import canonical


def generate():
    codes = defaultdict(set)
    for i,h,u,j,v in product('01', repeat=5):
        roles = ('0'+i+'1', u+j+v, '0'+h+'1', '110', '101', '111')
        code = canonical([list(map(int, row+'111')) for row in roles])
        codes[code].add(i+h+u+j+v)
    return codes


def recover(code):
    for p in permutations(range(5)):
        a,b,c,d,e = [''.join(code[5*r+s] for s in p) for r in p]
        if (a[0]+a[2:] == c[0]+c[2:] == '0111' and b[3:] == '11'
                and d == '11011' and e == '10111'):
            yield a[1]+c[1]+b[:3]


def classify(bits):
    i,h,u,j,v = bits
    p,q = (i+u).count('0'), (h+v).count('0')
    if p+q <= 1:
        return 'one','four'
    if (p,q,j) == (0,2,'1'):
        return 'one','small-C'
    return 'zero','first-moment'


def check_rates():
    for t in (.8,1.6):
        assert 3+3*log(t)-2*t+3*log(15/16) > .53
    for t in (.65,1.3):
        assert 1+log(t)-t+.35*(1+log(t/.35)) > .48
    assert 6*log(16/15)<log(2)
    assert .06*log(2)+.99*log(.75)<0
    assert 1.05*log(2) < .99*log(4)
    # Two independent Poisson masses cannot both be near their means
    # when c >= 2, a <= 1.05L, b >= .99L.
    assert 3*.99 > 1.05


def check_loop_pair(codes):
    # Same label order in both matrices, even when canonical orders differ.
    pair = []
    for j,expected in enumerate(('zero','one')):
        rows = ('011111', f'1{j}0111', '001111', '110111', '101111', '111111')
        pair.append(''.join(rows))
        key = canonical([list(map(int, row)) for row in rows])
        bits = f'101{j}0'
        assert codes[key] == {bits} and classify(bits)[0] == expected
    assert [divmod(i,6) for i,(a,b) in enumerate(zip(*pair)) if a != b] == [(1,1)]


def run():
    check_rates()
    pending = set((DATA/'six_point_after_chain.txt').read_text().splitlines())
    initial = set((DATA/'six_point_open.txt').read_text().splitlines())
    with (DATA/'minimal_zero_through_five.csv').open() as f:
        minimal = {r['peripheral_bits'] for r in csv.DictReader(f)}
    codes = generate()
    check_loop_pair(codes)
    assert len(codes)==31 and sum(map(len,codes.values()))==32
    for key in pending | codes.keys():
        assert set(recover(key)) == codes.get(key,set())
    rows = []
    for key, params in sorted(codes.items()):
        rules = {classify(s) for s in params}
        assert len(rules)==1
        limit,rule = rules.pop()
        if key in pending:
            assert not has_zero_image(key,minimal)
        else:
            assert key not in initial and limit=='zero'
        rows.append((key,'|'.join(sorted(params)),limit,rule,
                     'new' if key in pending else 'earlier'))
    counts = Counter(row[-2:] for row in rows)
    assert counts == {('first-moment','new'):17, ('first-moment','earlier'):3,
                      ('four','new'):10, ('small-C','new'):1}
    rest = sorted(pending-codes.keys())
    assert len(rest)==434
    with (DATA/'six_point_fork.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('code','ihujv','limit','rule','stage'))
        writer.writerows(rows)
    (DATA/'six_point_after_fork.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts, 'remaining',len(rest))


if __name__=='__main__':
    run()
