"""Check the last seven codes, weak counts, and complete fair central census.

Run with --write to regenerate the CSV. Without it, compare to the checked-in copy.
The checks are finite and do not certify the asymptotic arguments.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
from math import ceil, lgamma, log, log2, sqrt
from pathlib import Path

from five_point_census import census

CSV = Path(__file__).resolve().parent / 'results' / 'five_point_fair.csv'
# Canonical codes, order of labels W,V,R,M (I omits R), and auxiliary column tests.
POSITIVE = (
    ('0011111101101111', 'ACD', 'V'),
    ('0111010111101111', 'ABCD', 'VR'),
    ('0111011110101111', 'ABCD', 'R'),
    ('1001111011111011', 'BDAC', 'R'),
    ('1011011101111101', 'ABCD', ''),
)
ZERO = '0011110101111101'
OSC = '0111010101111101'


def check_orbits(verdicts):
    # Form orbits by directly relabelling each representative.
    labels = set()
    orders = list(permutations(range(4)))
    for code in verdicts:
        orbit = {''.join(code[4*i+j] for i in order for j in order)
                 for order in orders}
        assert code == min(orbit) and labels.isdisjoint(orbit)
        labels.update(orbit)
    assert len(labels) == 65536
    for key, _, _ in POSITIVE:
        assert verdicts[key] == 'final overlap one'
    assert verdicts[ZERO] == 'reversal zero' and verdicts[OSC] == 'oscillates'
    assert [i for i in range(16) if ZERO[i] != OSC[i]] == [1, 4]


def check_internal():
    for s in range(2, 6):
        patterns = []
        for other, loop in product(range(2), repeat=2):
            matrices = set()
            for x in range(s):
                rows = tuple((loop if i == x else other) << x for i in range(s))
                matrices.add(rows)
            assert len(matrices) == (s if other or loop else 1)
            assert all(matrices.isdisjoint(m) for m in patterns)
            patterns.append(matrices)
    # Check the conditional miss probability for two c-sets at distance d.
    for c in range(1, 6):
        for d in range(c+1):
            first = (1 << c)-1
            second = first << d
            samples = [i for i in range(1 << (c+d)) if i & first]
            count = sum(not i & second for i in samples)
            assert count * (2**c-1) * 2**d == len(samples)*(2**d-1)


def check_mean(index, L):
    # Compute Q directly from the target bits, not the table of factored means.
    code, order, column_groups = POSITIVE[index]
    a = round(L-log2(L)-1)
    sizes = dict(W=a, V=a+1, R=a+2, M=ceil(L+2*log2(L)))
    if index == 0:
        del sizes['R']
        sizes['V'] = a+2
    if index == 1:
        sizes['V'] = round(L-log2(L)-log2(5/8))
        sizes['E'] = ceil(5*L/4)-sizes['R']
    if index == 4:
        sizes['R'] = a+1
    ids = {'ABCD'.index(label): sizes[group]
           for label, group in zip(order, 'WVM' if index == 0 else 'WVRM')}
    Q = sum(ids[i]*ids[j] for i in ids for j in ids if code[4*i+j] == '0')
    Q += sizes.get('E', 0)*sizes['V']
    support = sum(sizes.values())
    # For L >= 10000, the omitted falling-factorial and log(1-q) corrections
    # are bounded by O(L^2 / 2^L). Keep powers of two in scaled form.
    lam = {k: 2.0**(L-v) for k, v in sizes.items() if k != 'E'}
    direct = ((L*support-Q)*log(2)-sum(lgamma(i+1) for i in sizes.values())
              - sum(lam.values())-sum(lam[k] for k in column_groups))/L
    t = 1.25
    F = t*log(t)-(t-1)*log(t-1)
    J = lambda x: x-1-log(x)
    X, Y = J(lam['W']/(2*L)), J(2*lam['V']/(t*L))
    expected = (log(2)-3*X, log(2)-3*X-t*(log(2)+Y)+F,
                log(2)-4*X, log(2)-4*X, 2*log(2)-4*X)[index]
    assert direct > 0.15 and abs(direct-expected) < 0.02, (index, L, direct, expected)
    return direct


def check_pool_bound():
    t = 1.25
    F = t*log(t)-(t-1)*log(t-1)
    worst = max(x-1-log(x) for x in (1/sqrt(2), sqrt(2)))
    assert worst < 0.068 and F < 0.626 < log(2)
    assert log(2)-3*worst-t*(log(2)+worst)+F > 0.16
    for i in range(5):
        rates = [check_mean(i, L) for L in range(10000, 20001, 41)]
        print('case', i+1, 'minimum sampled scaled log mean', round(min(rates), 6))


def run(write):
    classified = {}
    _, pending = census(classified)
    assert len(classified) == 3044 and not pending
    check_orbits(classified)
    check_internal()
    check_pool_bound()
    lines = ['peripheral_bits,limit,rule']
    totals = Counter()
    for key, rule in sorted(classified.items()):
        limit = 'oscillates' if rule == 'oscillates' else rule.split()[-1]
        assert limit in ('one', 'zero', 'oscillates')
        totals[limit] += 1
        lines.append(f'{key},{limit},{rule}')
    assert totals == {'zero': 2966, 'one': 74, 'oscillates': 4}
    data = '\n'.join(lines)+'\n'
    if write:
        CSV.write_bytes(data.encode('ascii'))
    assert CSV.read_text(encoding='ascii') == data
    print('Checked all 65536 labelled matrices and 3044 CSV rows:', totals)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    run(parser.parse_args().write)
