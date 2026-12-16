"""Fair-edge five-point census using local obstructions and proper images."""
from collections import Counter
from itertools import permutations, product

from four_point_census import complete_core_signature, partitions, quotient
from local_missing_core import classify
from manuscript_census_crosscheck import POSITIVE4, ZERO3


def canonical(matrix):
    return min(''.join(str(matrix[i][j]) for i in order for j in order)
               for order in permutations(range(1, len(matrix))))


def vanishing_image(matrix):
    for blocks in partitions(len(matrix)):
        size = max(blocks) + 1
        if size in (1, len(matrix)):
            continue
        image = quotient(matrix, blocks)
        if image is None:
            continue
        code = canonical([[int(j in row) for j in range(size)] for row in image])
        if code == '0' or code in ZERO3 or (size == 4 and code not in POSITIVE4):
            return size
    return None


def census():
    counts = Counter()
    unresolved = []
    seen = set()
    for bits in product((0, 1), repeat=16):
        matrix = [[1]*5] + [[1, *bits[i:i+4]] for i in range(0, 16, 4)]
        key = canonical(matrix)
        if key in seen:
            continue
        seen.add(key)
        rows = [sum((1-edge) << j for j, edge in enumerate(row[1:]))
                for row in matrix[1:]]
        old, excess = classify(rows)
        if old or excess:
            counts['direct zero'] += 1
            continue
        size = vanishing_image(matrix)
        positive = complete_core_signature(matrix)
        if positive and size:
            raise AssertionError(key)
        if size:
            counts['quotient zero'] += 1
        elif positive:
            counts['core one'] += 1
        else:
            unresolved.append(key)
    if len(seen) != 3044 or counts['direct zero'] != 2820:
        raise AssertionError(counts)
    print(counts, 'unresolved:', len(unresolved))
    print(*sorted(unresolved), sep='\n')


if __name__ == '__main__':
    census()
