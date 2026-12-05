"""Exact counts by edge count and map multiplicity, including source loops."""

from collections import Counter, defaultdict
from itertools import product
from math import comb

from exact_random_frames import F0001, F1001, surjections


def row_dynamic_program(n, target):
    """Merge source-row prefixes with the same surviving labelled maps."""
    maps = surjections(n)
    # Each packed coefficient counts at most 2^(n*n) source relations.
    width = n*n + 1
    mask = (1 << width) - 1
    states = {(1 << len(maps)) - 1: 1}
    for vertex in range(n):
        possible = [0] * (1 << n)
        for index, labels in enumerate(maps):
            required = {j for j, edge in enumerate(target[labels[vertex]]) if edge}
            for row in range(1 << n):
                image = {labels[v] for v in range(n) if row & (1 << v)}
                if image == required:
                    possible[row] |= 1 << index
        next_states = defaultdict(int)
        for surviving, polynomial in states.items():
            for row, row_maps in enumerate(possible):
                remaining = surviving & row_maps
                if remaining:
                    next_states[remaining] += polynomial << (width * row.bit_count())
        states = next_states
    grouped = defaultdict(int)
    for surviving, polynomial in states.items():
        grouped[surviving.bit_count()] += polynomial
    histogram = Counter()
    for multiplicity, polynomial in grouped.items():
        for edges in range(n*n+1):
            coefficient = (polynomial >> (width*edges)) & mask
            if coefficient:
                histogram[edges, multiplicity] = coefficient
    return histogram


def enumerate_by_map(n, target):
    """Generate all compatible graphs per map using allowed destination fibres."""
    counts = bytearray(1 << (n*n))
    maps = surjections(n)
    assert len(maps) <= 255
    for labels in maps:
        fibres = [sum(1 << v for v in range(n) if labels[v] == j) for j in range(3)]
        choices = []
        for vertex, label in enumerate(labels):
            needed = [f for j, f in enumerate(fibres) if target[label][j]]
            allowed = sum(needed)
            choices.append([row << (vertex*n) for row in range(1 << n)
                            if row & ~allowed == 0 and all(row & f for f in needed)])
        for rows in product(*choices):
            counts[sum(rows)] += 1
    return Counter((graph.bit_count(), count)
                   for graph, count in enumerate(counts) if count)


def audit_repeated_pairs():
    """Check the explicit F0001 maps obtained by attaching independent pairs."""
    checked = 0
    for n in range(3, 20):
        pairs, extra = divmod(n-3, 2)
        rows = [(1,), (0, 1, 2), (1, 2)]
        for i in range(pairs):
            u = 3 + 2*i
            rows.extend([(1, u+1), (1, 2, u)])
        if extra:
            rows.append((1,))
        for choices in product(((1, 0), (2, 2)), repeat=pairs):
            labels = [1, 0, 2]
            for pair in choices:
                labels.extend(pair)
            if extra:
                labels.append(1)
            assert set(labels) == {0, 1, 2}
            for vertex, row in enumerate(rows):
                expected = {j for j, edge in enumerate(F0001[labels[vertex]]) if edge}
                assert {labels[y] for y in row} == expected
            checked += 1
    print(f"{checked} explicit maps verified across n=3,...,19")


def main():
    for name, target in [('F0001', F0001), ('F1001', F1001)]:
        hist = row_dynamic_program(5, target)
        assert hist == enumerate_by_map(5, target)
        by_edges = [sum(v for (e, _), v in hist.items() if e == edges)
                    for edges in range(26)]
        assert all(value <= comb(25, e) for e, value in enumerate(by_edges))
        by_maps = Counter()
        for (_, multiplicity), count in hist.items():
            by_maps[multiplicity] += count
        print(name, 'source counts by number of edges:', by_edges)
        print('sources:', sum(by_edges), 'maps:', sum(k*v for k, v in by_maps.items()))
        print('sources by positive map multiplicity:', sorted(by_maps.items()))
    audit_repeated_pairs()


if __name__ == '__main__':
    main()
