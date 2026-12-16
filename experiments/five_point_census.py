"""Fair-edge five-point census using local obstructions and proper images."""
from collections import Counter
from itertools import permutations, product

from four_point_census import complete_core_signature, partitions, quotient
from local_missing_core import classify
from manuscript_census_crosscheck import POSITIVE4, ZERO3


def forced_patterns():
    patterns = {}
    for name, missing in (
        ('small forced one', [(1, 1), (2, 1), (2, 3), (4, 2)]),
        ('small forced one', [(1, 1), (2, 1), (2, 3), (3, 2), (4, 2)]),
        ('two sided one', [(1, 1), (1, 2), (3, 1), (4, 3)]),
        ('marked row one', [(1, 1), (1, 2), (3, 1), (3, 2), (4, 2)]),
        ('marked row one', [(1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 2)]),
        ('parallel one', [(1, 1), (2, 1), (3, 3), (4, 3)]),
        ('chain one', [(1, 1), (2, 1), (3, 2), (4, 3)]),
        ('thin one', [(1, 1), (2, 1), (2, 3), (4, 3)]),
        ('double zero', [(1, 1), (2, 1), (2, 3), (2, 4)]),
    ):
        matrix = [[1]*5 for _ in range(5)]
        for i, j in missing:
            matrix[i][j] = 0
        patterns[canonical(matrix)] = name
    return patterns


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


def missing_forest(matrix, large):
    # Each absent arrow gives an undirected edge, retaining loops and multiplicity.
    component = {i: i for i in large}
    for i in large:
        for j in large:
            if matrix[i][j]:
                continue
            old, new = component[i], component[j]
            if old == new:
                return False
            for vertex in large:
                if component[vertex] == old:
                    component[vertex] = new
    return True


def signature_reserve(matrix, allow_forest=False):
    labels = range(len(matrix))
    for flags in product((0, 1), repeat=len(matrix)-1):
        small = [j for j in labels if j and flags[j-1]]
        large = [j for j in labels if j not in small]
        sources = {i for i in large if any(not matrix[i][j] for j in large)}
        if allow_forest:
            if not missing_forest(matrix, large):
                continue
        elif any(sum(1-matrix[i][j] for i in large) > int(j not in sources)
                 for j in large):
            continue
        reps = [j for j in large if j not in sources and all(row[j] for row in matrix)]
        if len({tuple(matrix[i][j] for j in small) for i in reps}) == 2**len(small):
            return True
    return False


def split_fibre(matrix):
    # A universal centre can split in either construction. In the
    # two-stage construction the rows missing A can also split.
    for i, j in permutations(range(len(matrix)), 2):
        if i >= j or matrix[i] != matrix[j] or not all(row[j] for row in matrix):
            continue
        if not all(row[i] for row in matrix):
            continue
        smaller = [row[:j] + row[j+1:] for k, row in enumerate(matrix) if k != j]
        code = canonical(smaller)
        if code == '011011101' or (code == '011010111' and all(matrix[i])):
            return True
    return False


def blocked_witness(matrix):
    for b, a in permutations(range(1, len(matrix)), 2):
        if matrix[b][b] or matrix[a][b]:
            continue
        missing = [i for i, row in enumerate(matrix) if not row[b]]
        if all(not matrix[i][a] and not matrix[a][i] for i in missing):
            return True
    return False


def local_permutation(matrix, exceptions=False):
    for mask in range(1, 1 << (len(matrix)-1)):
        core = {j+1 for j in range(len(matrix)-1) if mask >> j & 1}
        missed = [{j for j in core if not row[j]} for row in matrix]
        if any(len(missed[i]) != 1 for i in core):
            continue
        if set().union(*(missed[i] for i in core)) != core:
            continue
        singles = [i for i in range(len(matrix)) if i not in core and len(missed[i]) == 1]
        if not singles:
            return True
        if exceptions:
            free = [i for i in singles if all(matrix[j][i] for j in core)]
            if (all(not matrix[i][i] for i in free)
                    and len({next(iter(missed[i])) for i in free}) == len(free)):
                return True
    return False


def three_label_balance(matrix):
    for a, b, c in permutations(range(1, len(matrix)), 3):
        if matrix[a][a] or matrix[b][c]:
            continue
        if (matrix[a][b] and matrix[b][a]) or (matrix[a][c] and matrix[c][a]):
            continue
        if all(row[a] and row[c] for i, row in enumerate(matrix) if i not in (a, b, c)):
            return True
    return False


def census():
    patterns = forced_patterns()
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
        positive = complete_core_signature(matrix)
        reserve = signature_reserve(matrix)
        forest = signature_reserve(matrix, allow_forest=True)
        if reserve and not forest:
            raise AssertionError(key)
        split = split_fibre(matrix)
        predicts_one = positive or forest or split or patterns.get(key, '').endswith(' one')
        double_zero = patterns.get(key) == 'double zero'
        blocked = blocked_witness(matrix)
        perm_zero = local_permutation(matrix)
        extended = local_permutation(matrix, exceptions=True)
        balance = three_label_balance(matrix)
        oscillates = key in ('0011001100110111', '0011011100111011')
        if oscillates and (old or excess or blocked or extended or balance or predicts_one or double_zero):
            raise AssertionError(key)
        if (old or excess or double_zero or blocked or extended or balance) and predicts_one:
            raise AssertionError(key)
        if old or excess:
            counts['direct zero'] += 1
            continue
        size = vanishing_image(matrix)
        if (predicts_one or oscillates) and size:
            raise AssertionError(key)
        if size:
            counts['quotient zero'] += 1
        elif positive:
            counts['core one'] += 1
        elif reserve:
            counts['reserve one'] += 1
        elif split:
            counts['split one'] += 1
        elif forest:
            counts['forest one'] += 1
        elif key in patterns:
            counts[patterns[key]] += 1
        elif blocked:
            counts['blocked zero'] += 1
        elif perm_zero:
            counts['local permutation zero'] += 1
        elif extended:
            counts['exception zero'] += 1
        elif balance:
            counts['balance zero'] += 1
        elif oscillates:
            counts['oscillates'] += 1
        else:
            unresolved.append(key)
    if len(seen) != 3044 or counts['direct zero'] != 2820:
        raise AssertionError(counts)
    print(counts, 'unresolved:', len(unresolved))
    print(*sorted(unresolved), sep='\n')
    return counts, unresolved


if __name__ == '__main__':
    census()
