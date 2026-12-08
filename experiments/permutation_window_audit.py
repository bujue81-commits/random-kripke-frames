"""Audit ordered-coordinate overlaps and relabelling costs for permutation targets."""

from itertools import combinations, permutations


def forbidden(blocks, successor):
    return {(x, y) for i, block in enumerate(blocks)
            for x in block for y in blocks[successor[i]]}


def audit(r, size, vertices):
    anchor = tuple(frozenset(range(i * size, (i + 1) * size)) for i in range(r))
    choices = [frozenset(s) for s in combinations(range(vertices), size)]
    permutations_r = list(permutations(range(r)))
    first = {s: forbidden(anchor, s) for s in permutations_r}
    cases = relabels = 0
    for blocks in permutations(choices, r):
        if len(frozenset.union(*blocks)) != r * size:
            continue
        h = [[len(u & v) for v in blocks] for u in anchor]
        square_bound = sum(x*x for row in h for x in row)
        pure = set(anchor) == set(blocks)
        if pure:
            tau = tuple(anchor.index(block) for block in blocks)
        for s in permutations_r:
            actual = len(first[s] & forbidden(blocks, s))
            predicted = sum(h[i][j] * h[s[i]][s[j]] for i in range(r) for j in range(r))
            assert actual == predicted <= square_bound
            if pure:
                matches = sum(tau[s[j]] == s[tau[j]] for j in range(r))
                assert actual == size**2 * matches
                assert (first[s] == forbidden(blocks, s)) == (matches == r)
                relabels += 1
            cases += 1
    return cases, relabels


if __name__ == "__main__":
    for profile in [(2, 2, 6), (3, 2, 7), (4, 1, 6)]:
        total, pure = audit(*profile)
        print(f"{profile}: {total} overlap checks, including {pure} pure relabellings")
