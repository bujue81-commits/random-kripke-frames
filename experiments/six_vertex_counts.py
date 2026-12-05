"""Count labelled sources by conditioning on a distinguished surjection."""

from collections import Counter, defaultdict
from itertools import combinations
from math import factorial, prod

from exact_random_frames import F0001, F1001, surjections
from five_vertex_counts import enumerate_by_map


def census(n, target):
    order = len(target)
    maps = surjections(n, order)
    index = {labels: i for i, labels in enumerate(maps)}
    # A mask lists all maps surviving one particular source row.
    row_maps = [[0] * (1 << n) for _ in range(n)]
    for i, labels in enumerate(maps):
        fibres = [sum(1 << v for v in range(n) if labels[v] == j) for j in range(order)]
        for row in range(1 << n):
            image = tuple(int(bool(row & f)) for f in fibres)
            for v, label in enumerate(labels):
                if image == target[label]:
                    row_maps[v][row] |= 1 << i

    width = n*n + 1
    digit = (1 << width) - 1
    incidences = Counter()
    for cuts in combinations(range(1, n), order-1):
        bounds = (0, *cuts, n)
        sizes = tuple(b-a for a, b in zip(bounds, bounds[1:]))
        anchor = tuple(label for label, size in enumerate(sizes) for _ in range(size))
        copies = factorial(n) // prod(factorial(s) for s in sizes)
        anchor_bit = 1 << index[anchor]
        choices = [[(mask, width*row.bit_count()) for row, mask in enumerate(table)
                    if mask & anchor_bit] for table in row_maps]
        states = {(1 << len(maps))-1: 1}
        for allowed in sorted(choices, key=len):
            merged = defaultdict(int)
            for surviving, packed in states.items():
                for mask, shift in allowed:
                    merged[surviving & mask] += packed << shift
            states = merged
        for surviving, packed in states.items():
            k = surviving.bit_count()
            for e in range(n*n+1):
                count = (packed >> (width*e)) & digit
                if count:
                    incidences[e, k] += copies * count
    result = Counter()
    for (e, k), total in incidences.items():
        count, remainder = divmod(total, k)
        assert remainder == 0
        result[e, k] = count
    return result


def verify_moments(n, target, hist):
    """Independently count maps and ordered pairs of distinct maps by source edge count."""
    maps = surjections(n, len(target))
    width = n*n + (len(maps)**2).bit_length() + 1
    all_rows = range(1 << n)
    weights = [1 << (width * row.bit_count()) for row in all_rows]
    signatures = []
    for labels in maps:
        allowed = [0] * len(target)
        for row in all_rows:
            image = {labels[y] for y in range(n) if row & (1 << y)}
            for i in range(len(target)):
                if image == {j for j, bit in enumerate(target[i]) if bit}:
                    allowed[i] |= 1 << row
        signatures.append(tuple(allowed[label] for label in labels))
    cache = {0: 0}

    def row_polynomial(mask):
        if mask not in cache:
            cache[mask] = sum(weight for i, weight in enumerate(weights) if mask & (1 << i))
        return cache[mask]

    first = sum(prod(row_polynomial(mask) for mask in a) for a in signatures)
    second = 0
    for a, b in combinations(signatures, 2):
        overlap = [x & y for x, y in zip(a, b)]
        if all(overlap):
            second += 2 * prod(row_polynomial(mask) for mask in overlap)
    assert first == sum(count*k << (width*e) for (e,k),count in hist.items())
    assert second == sum(count*k*(k-1) << (width*e) for (e,k),count in hist.items())


def check_extremizers(name, target, hist):
    """Verify orbit representatives against the number of maximizers in the census."""
    # Vertex zero joins all five peripheral vertices in both directions.
    leaves = list(range(1, 6))
    representatives = []
    if name == 'F1001':
        representatives.append([[0, *leaves]] + [[0, v] for v in leaves])
    else:
        for loop in (False, True):
            hub = [0, *leaves] if loop else leaves
            cycle = [[0, 1 + (i-1) % 5, 1 + (i+1) % 5] for i in range(5)]
            representatives.append([hub, *cycle])
    maximum = max(k for _, k in hist)
    labelled = 0
    for rows in representatives:
        valid = sum(all({labels[y] for y in row}
                        == {j for j, edge in enumerate(target[labels[x]]) if edge}
                        for x, row in enumerate(rows)) for labels in surjections(6))
        assert valid == maximum
        # Hub is unique. Its five neighbours form five isolated looped vertices
        # or an undirected pentagon, with 120 or 10 automorphisms respectively.
        labelled += factorial(6) // (120 if name == 'F1001' else 10)
    assert labelled == sum(count for (_, k), count in hist.items() if k == maximum)


if __name__ == '__main__':
    for name, target in [('F0001', F0001), ('F1001', F1001)]:
        assert census(5, target) == enumerate_by_map(5, target)
        hist = census(6, target)
        verify_moments(6, target, hist)
        check_extremizers(name, target, hist)
        by_maps = Counter()
        by_edges = Counter()
        for (e, k), value in hist.items():
            by_maps[k] += value
            by_edges[e] += value
        print(name, 'sources', sum(by_edges.values()), 'maps', sum(k*v for k,v in by_maps.items()))
        print('by maps', sorted(by_maps.items()))
        print('by edges', [by_edges[e] for e in range(37)])
