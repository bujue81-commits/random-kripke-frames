"""Finite audits for COLOUR_RECOVERY.md. The asymptotic theorem is a hand proof."""
from collections import Counter
import csv
from itertools import product
from math import factorial, prod
from pathlib import Path
import sys

from row_sieve import key, read_code, decision
from test_assignments_audit import union

RESULTS = Path(__file__).with_name('results')


def signature(row, colours):
    return union(1 << value for i, value in enumerate(colours) if row >> i & 1)


def stages(frame):
    c = tuple(range(len(frame)))
    yield c
    while True:
        names = {}
        nxt = tuple(names.setdefault(signature(row, c), len(names)) for row in frame)
        if c == nxt:
            return
        assert len(names) < len(set(c))
        yield nxt
        c = nxt


def recoverable(frame, colours):
    sources = {}
    for row, a in zip(frame, colours, strict=True):
        if sources.setdefault(signature(row, colours), a) != a:
            return False
    return True


def partitions(n):
    if not n:
        yield ()
        return
    for c in partitions(n-1):
        for i in range(max(c, default=-1)+2):
            yield c+(i,)


def support_blocks(rows):
    # Two types could have the same set of successor blocks exactly when
    # the maximal shared list can supply each of their two hit masks.
    blocks = [{row} for row in sorted(rows)]
    if any(h != union(m for m, _ in rows if not m & ~h) for _, h in rows):
        raise ValueError('A hit mask cannot be realised by the listed memberships.')

    def possible(h, k):
        a = b = 0
        for block in blocks:
            left = [m for m, _ in block if not m & ~h]
            right = [m for m, _ in block if not m & ~k]
            if left and right:
                a |= union(left)
                b |= union(right)
        return a == h and b == k

    while True:
        pair = next(((i, j) for i in range(len(blocks)) for j in range(i)
                     if any(possible(h, k) for _, h in blocks[i] for _, k in blocks[j])), None)
        if pair is None:
            return blocks
        i, j = pair
        blocks[j].update(blocks.pop(i))


def central(bits):
    r = 0
    while r*r < len(bits):
        r += 1
    if r*r != len(bits) or set(bits)-{'0', '1'}:
        raise ValueError('Expected the binary square outside the centre.')
    return ((1 << (r+1))-1,) + tuple(
        1 + sum(2 << j for j in range(r) if bits[i*r+j] == '1') for i in range(r))


def small_audit():
    count = 0
    for n in range(1, 5):
        tests = list(partitions(n))
        for frame in product(range(1 << n), repeat=n):
            terminal = list(stages(frame))[-1]
            assert recoverable(frame, terminal)
            assert all(not recoverable(frame, c) or all(
                terminal[i] != terminal[j] or c[i] == c[j]
                for i in range(n) for j in range(i)) for c in tests)
            count += 1
    assert count == 66066
    print('Recovery equivalence on all labelled frames through order four:', count)


def weights(m, variant):
    # Integer numerators with common denominator m*(m+1)/2.
    d = m*(m+1)//2
    for u in range(1 << m):
        if variant == 0:
            yield tuple(d*int(i == (u+1) % m) for i in range(m))
        elif variant == 1:
            yield tuple(1+(i+u) % m for i in range(m))
        else:
            yield tuple(int(i == (u+2) % m) + (d-1)*int(i == (u+1) % m)
                        for i in range(m))


def mass(sizes, numerators, p, q):
    # Each destination is sampled with probability p/q. Empty labels never hit.
    m = len(sizes)
    d = sum(numerators[0])
    def factor(a, present):
        return q**a-(q-p)**a if present else (q-p)**a
    probs = [prod(factor(a, u >> j & 1) for j, a in enumerate(sizes))
             for u in range(1 << m)]
    n = sum(sizes)
    assert sum(probs) == q**n
    output = [sum(v*w[i] for v, w in zip(probs, numerators, strict=True)) for i in range(m)]
    assert sum(output) == d*q**n
    arrangements = factorial(n)//prod(factorial(k) for k in sizes)
    return arrangements*prod(v**k for v, k in zip(output, sizes, strict=True))


def moment_audit():
    # Check each count vector separately, including empty labels.
    checked = 0
    for n in range(1, 4):
        for m in (2, 3):
            for variant in range(3):
                w = list(weights(m, variant))
                for p, q in ((1, 2), (1, 3), (3, 4)):
                    actual = Counter()
                    for c in product(range(m), repeat=n):
                        sizes = tuple(c.count(i) for i in range(m))
                        lookup = [w[signature(row, c)] for row in range(1 << n)]
                        for frame in product(range(1 << n), repeat=n):
                            edge_count = sum(u.bit_count() for u in frame)
                            actual[sizes] += (p**edge_count*(q-p)**(n*n-edge_count) *
                                              prod(lookup[row][i] for row, i in zip(frame, c)))
                    for sizes, total in actual.items():
                        assert total == mass(sizes, w, p, q)
                        checked += 1
    print('Weighted moments by size vector:', checked)


def census():
    with (RESULTS/'five_point_fair.csv').open(encoding='utf-8') as f:
        entries = list(csv.DictReader(f))
    assert len(entries) == len({row['peripheral_bits'] for row in entries}) == 3044
    report = Counter()
    for row in entries:
        frame = central(row['peripheral_bits'])
        colours = list(stages(frame))[-1]
        size = len(set(colours))
        assert size == len(support_blocks({(1 << i, h) for i, h in enumerate(frame)}))
        assert recoverable(frame, colours)
        report[size, row['limit']] += 1
        if size > 1:
            assert row['limit'] == 'zero'
    assert report == {(1, 'zero'): 271, (1, 'one'): 74, (1, 'oscillates'): 4,
                      (2, 'zero'): 245, (3, 'zero'): 305, (4, 'zero'): 666, (5, 'zero'): 1479}
    print('Five-point terminal sizes:', sorted(report.items()))
    # Check every remaining support independently. Exact support is essential for the negative verdict.
    prior = (RESULTS/'two_test_after_rules.txt').read_text().splitlines()
    removed = [s for s in prior if len(support_blocks(read_code(s))) > 1]
    assert removed == ['03/1/2/-', '03/2/1/-']
    assert all(decision(dict.fromkeys(read_code(s), 1))[0] == 'unknown' for s in removed)
    assert [s for s in prior if s not in removed] == (
        RESULTS/'two_test_after_recovery.txt').read_text().splitlines()
    print('Recovery exclusions:', removed, 'remaining up to exchange:', len(prior)-len(removed))


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) == 3 and sys.argv[1] == '--target':
        chain = list(stages(central(sys.argv[2])))
        print('Successive colours:', chain)
        print('Image probability tends to zero.' if len(set(chain[-1])) > 1
              else 'No conclusion from colour recovery.')
        return
    if len(sys.argv) == 3 and sys.argv[1] == '--support':
        blocks = support_blocks(read_code(sys.argv[2]))
        print('Terminal blocks:', sorted(map(key, blocks)))
        print('Exact support probability tends to zero.' if len(blocks) > 1
              else 'No conclusion from colour recovery.')
        return
    if len(sys.argv) > 1:
        raise ValueError('Use --target with a peripheral square or --support with a table.')
    moment_audit()
    census()
    small_audit()


if __name__ == '__main__':
    main()
