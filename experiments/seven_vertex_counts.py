"""Seven-point exact census and the F0001 triangle-free-complement criterion."""

import argparse
import csv
from itertools import combinations
from math import factorial
from pathlib import Path

from exact_random_frames import F0001, F1001, surjections
from six_vertex_counts import census, verify_moments


def row_tests(n, target):
    masks = [[0] * (1 << n) for _ in range(n)]
    for i, labels in enumerate(surjections(n)):
        for row in range(1 << n):
            image = {labels[v] for v in range(n) if row & (1 << v)}
            for vertex, label in enumerate(labels):
                if image == {j for j, bit in enumerate(target[label]) if bit}:
                    masks[vertex][row] |= 1 << i
    return masks


def direct_count(rows, masks):
    surviving = masks[0][rows[0]]
    for vertex, row in enumerate(rows[1:], 1):
        surviving &= masks[vertex][row]
    return surviving.bit_count()


def complement_rows(h):
    full = (1 << len(h)) - 1
    return [full ^ (1 << v) ^ neighbours for v, neighbours in enumerate(h)]


def count_from_triangle_free(h):
    """h is the adjacency list in bit masks of a triangle-free simple graph."""
    g = complement_rows(h)
    valid = 0
    for a, b_fibre in enumerate(h):
        c_fibre = g[a]
        if b_fibre.bit_count() < 2 or not c_fibre:
            continue
        if all(row & c_fibre for v, row in enumerate(g) if v != a) and all(
            row & b_fibre for v, row in enumerate(g) if (1 << v) & c_fibre
        ):
            valid += 1
    return valid


def verify_simple_graphs():
    checked = 0
    for n in range(3, 7):
        masks = row_tests(n, F0001)
        edges = list(combinations(range(n), 2))
        for edge_mask in range(1 << len(edges)):
            h = [0]*n
            for i, (u, v) in enumerate(edges):
                if edge_mask & (1 << i):
                    if h[u] & h[v]:
                        break
                    h[u] |= 1 << v
                    h[v] |= 1 << u
            else:
                assert count_from_triangle_free(h) == direct_count(complement_rows(h), masks)
                checked += 1
    return checked


def verify_directed_bound():
    """Check the extendible-clique upper bound on all four-vertex relations."""
    n = 4
    masks = row_tests(n, F0001)
    for graph in range(1 << (n*n)):
        rows = [(graph >> (v*n)) & 15 for v in range(n)]
        missing = [sum(1 << w for w in range(n) if w != v and
                       not rows[v] & (1 << w) and not rows[w] & (1 << v))
                   for v in range(n)]
        bound = 0
        for a in range(1, 16):
            common = 15
            for v in range(n):
                if a & (1 << v):
                    if rows[v] & a:
                        break
                    common &= missing[v]
            else:
                bound += bool(common)
        assert direct_count(rows, masks) <= bound
    return 1 << (n*n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv', type=Path, help='write positive (edge count, multiplicity) cells')
    args = parser.parse_args()
    cells = []
    for name, target in [('F0001', F0001), ('F1001', F1001)]:
        hist = census(7, target)
        verify_moments(7, target, hist)
        maximum = max(k for _, k in hist)
        extremizers = sum(count for (_, k), count in hist.items() if k == maximum)
        if name == 'F0001':
            cycle = [(1 << ((v-1) % 7)) | (1 << ((v+1) % 7)) for v in range(7)]
            rows = complement_rows(cycle)
            assert extremizers == factorial(7)//14 and maximum == 7
        else:
            rows = [127] + [1 | (1 << v) for v in range(1, 7)]
            assert extremizers == 7 and maximum == 62
        assert direct_count(rows, row_tests(7, target)) == maximum
        print(name, 'sources', sum(hist.values()), 'maps',
              sum(k*count for (_, k), count in hist.items()), 'maximum', maximum,
              'maximizers', extremizers, flush=True)
        cells.extend((name, e, k, count) for (e, k), count in sorted(hist.items()))
    print('Triangle-free complements checked:', verify_simple_graphs())
    print('Directed four-point bounds checked:', verify_directed_bound())
    if args.csv:
        with args.csv.open('w', newline='', encoding='utf-8') as output:
            writer = csv.writer(output)
            writer.writerow(('target', 'edges', 'labelled_maps', 'labelled_sources'))
            writer.writerows(cells)


if __name__ == '__main__':
    main()
