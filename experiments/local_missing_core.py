"""Count central targets up to peripheral relabelling, including extra centres."""
from itertools import permutations, product


def classify(rows):
    n = len(rows)
    incoming = [sum(row >> i & 1 for row in rows) for i in range(n)]
    protected = (1 << n) - 1
    for i, row in enumerate(rows):
        if incoming[i] == 0 and row.bit_count() == 1:
            protected &= ~row
    old = protected == (1 << n)-1 and all(
        incoming[i] + row.bit_count() >= 2 for i, row in enumerate(rows))
    best = 0
    subset = protected
    while subset:
        missing = sum((row & subset).bit_count() for i, row in enumerate(rows)
                      if subset >> i & 1)
        best = max(best, missing - subset.bit_count())
        subset = (subset-1) & protected
    return old, best


def census(n):
    perms = list(permutations(range(n)))
    seen = set()
    total = old_count = local_count = extra = 0
    for rows in product(range(1 << n), repeat=n):
        if rows in seen:
            continue
        total += 1
        for perm in perms:
            seen.add(tuple(sum(((rows[i] >> j) & 1) << k for k, j in enumerate(perm))
                           for i in perm))
        old, excess = classify(rows)
        old_count += old
        local_count += excess > 0
        extra += excess > 0 and not old
    if len(seen) != 2**(n*n):
        raise AssertionError('incomplete enumeration')
    print(f'{n+1} vertices: total={total}, old={old_count}, local={local_count}, '
          f'additional={extra}, union={old_count+extra}')


if __name__ == '__main__':
    for n in (2, 3, 4):
        census(n)
