"""Independent finite checks for the auxiliary fibre arguments."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, log, sqrt

from five_point_census import canonical, census, reciprocal_auxiliary
from three_label_audit import matrix


BEFORE = set("""
0011010111010111 0011101100110111 0011101101111011 0011110101111101
0011110111010111 0011111101101111 0111010101111101 0111010110111101
0111010111010111 0111010111101111 0111011110101111 1001111011111011
1011011101111101
""".split())


def generate():
    # Translate the rule into fixed zero and one positions, then enumerate free bits.
    hits = set()
    for v, t, r, d in permutations(range(4)):
        base = ['?']*16
        for i, j in [(v, v), (t, v), (t, r), (r, t)]:
            base[4*i+j] = '0'
        for i, j in [(v, r), (d, v), (d, t)]:
            base[4*i+j] = '1'
        free = [i for i, value in enumerate(base) if value == '?']
        for bits in product('01', repeat=len(free)):
            for index, bit in zip(free, bits):
                base[index] = bit
            hits.add(''.join(base))
    return hits


def code(missing):
    return canonical(matrix(''.join('0' if i+j in missing else '1'
                                    for i in 'VTRD' for j in 'VTRD')))


def check_marks():
    for s in range(2, 6):
        # Legal internal matrices of the three oscillating targets.
        classes = []
        for kind in range(3):
            patterns = set()
            for x in range(s):
                rows = [0]*s
                if kind == 1:
                    rows[x] = 1 << x
                if kind == 2:
                    rows = [0 if i == x else 1 << x for i in range(s)]
                patterns.add(tuple(rows))
            assert len(patterns) == (1 if kind == 0 else s)
            assert all(patterns.isdisjoint(previous) for previous in classes)
            classes.append(patterns)


def check_pool():
    # Enumerate a three-point pool with two T columns, one X row and all R tests.
    N = 3
    u = Q(1, 4)
    for b in (1, 2):
        direct = reverse = 0
        for rows in product(range(4), repeat=N):
            missed = [i for i, row in enumerate(rows) if not row]
            for x in range(1 << N):
                options = [i for i in range(N) if not (x >> i) & 1]
                for mode, chosen in enumerate((missed, options[:b])):
                    if len(chosen) != b or (mode and missed):
                        continue
                    mask = sum(1 << (i*N+j) for i in chosen for j in chosen)
                    count = sum(not (g & mask) for g in range(1 << (N*N)))
                    if mode:
                        reverse += count
                    else:
                        direct += count
        total = 1 << (3*N+N*N)
        rare = Q(1, 2**(b*b))
        assert Q(direct, total) == rare*comb(N, b)*u**b*(1-u)**(N-b)
        tail = sum(Q(comb(N, i), 2**N) for i in range(b, N+1))
        assert Q(reverse, total) == rare*(1-u)**N*tail


if __name__ == '__main__':
    for a in (sqrt(2), 1/sqrt(2)):
        assert 1+log(a) > 0.64 and a-1-log(a) < 0.08
    check_marks()
    check_pool()
    hits = generate()
    for n in range(65536):
        key = format(n, '016b')
        assert reciprocal_auxiliary(matrix(key)) == (key in hits), key
    zero = BEFORE & hits
    assert zero == {'0011010111010111', '0111010110111101'}
    base = {'VV', 'TV', 'RR', 'DR'}
    one = {code(base | {edge}) for edge in ('VR', 'RT', 'TR')}
    osc = code(base | {'TR', 'RV'})
    assert osc == '0011101100110111'
    assert len(one) == 3 and code(base | {'RT', 'TR'}) in zero
    classified = {}
    counts, pending = census(classified)
    assert all(classified[key] == 'reciprocal auxiliary zero' for key in zero)
    assert all(classified[key] == 'auxiliary one' for key in one)
    assert classified[osc] == 'oscillates'
    remaining = BEFORE-zero-one-{osc}
    assert len(remaining) == 7 and set(pending) <= remaining
    assert remaining-set(pending) <= classified.keys()
    print('Passed 65536 matrices, six new codes, pool counts and mark compatibility.')
