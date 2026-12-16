"""A -> A, C -> A and D -> B,C missing. Fair model, loops included."""
import csv
import math
from collections import Counter
from itertools import permutations, product
from pathlib import Path

from four_point_census import partitions, quotient
from six_point_splits import canonical

DATA = Path(__file__).parent / 'results'


def family():
    for i, h, u, j, v in product('01', repeat=5):
        signatures = ('0'+i+'1', u+j+v, '0'+h+'1', '100', '101', '111')
        matrix = [list(map(int, s+'111')) for s in signatures]
        yield canonical(matrix), i, h, u, j, v


def match(code):
    # Recover the roles without using the generator or canonicalization.
    for p in permutations(range(5)):
        a, b, c, d, e = [''.join(code[5*r+s] for s in p) for r in p]
        if (a[0]+a[2:] == c[0]+c[2:] == '0111' and b[3:] == '11'
                and d == '10011' and e == '10111'):
            yield (a[1], c[1], *b[:3])


def has_zero_image(code, minimal):
    mat = [[1]*6]+[[1, *map(int, code[i:i+5])] for i in range(0,25,5)]
    for blocks in partitions(6):
        size = max(blocks)+1
        if 2 <= size <= 5:
            q = quotient(mat, blocks)
            if q is not None and canonical([[int(i in row) for i in range(size)]
                                             for row in q]) in minimal:
                return True
    return False


def check_bounds():
    for t in (.8, 1.6):
        assert 3+3*math.log(t)-2*t+2*math.log(15/16) > .60
    assert 1.05*math.log2(1.5) < .99
    # Shared forced zeros for a second A with r old vertices, including
    # t in the first A and w in the first C. Ignore the four B columns.
    for a in range(1, 41):
        for r in range(a+1):
            for t in range(r+1):
                for w in range(r-t+1):
                    shared = (t+w)*t+(r-t-w)*w
                    assert 4*shared <= 4*a*r-r*(a-t)
    # Relaxed overlap deficit, including the four B positions.
    for a in range(4, 22):
        for r, ell, m, h in product(range(a+1), range(a+1), range(2*a+1), range(5)):
            total = r+ell+m+h
            for t in (0,r):  # affine in t
                loss4 = r*(a-t)+4*ell*(a-r)+4*m*(a-ell)+4*a*h
                assert 10*loss4 >= total*(a-t)


def run():
    check_bounds()
    pending = set((DATA/'six_point_after_marked_third.txt').read_text().splitlines())
    initial = set((DATA/'six_point_open.txt').read_text().splitlines())
    with (DATA/'minimal_zero_through_five.csv').open() as f:
        minimal = {r['peripheral_bits'] for r in csv.DictReader(f)}
    generated = {key: tuple(bits) for key, *bits in family()}
    assert len(generated) == 32
    found = {k: list(match(k)) for k in pending}
    assert {k for k in pending if found[k]} == generated.keys() & pending
    rows = []
    for k, bits in sorted(generated.items()):
        i,h,u,j,v = bits
        limit = 'one' if i+h+u+v == '1111' else 'zero'
        if k in pending:
            assert found[k] == [bits] and not has_zero_image(k, minimal)
        else:
            assert k not in initial and limit == 'zero'
        rows.append((k,*bits,limit,'new' if k in pending else 'earlier'))
    counts = Counter(row[-2:] for row in rows)
    assert counts == {('one','new'):2, ('zero','new'):27, ('zero','earlier'):3}
    rest = sorted(pending-generated.keys())
    assert len(rest)==462
    with (DATA/'six_point_chain.csv').open('w',newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(('code','i','h','u','j','v','limit','stage'))
        w.writerows(rows)
    (DATA/'six_point_after_chain.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts, 'remaining', len(rest))


if __name__ == '__main__':
    run()
