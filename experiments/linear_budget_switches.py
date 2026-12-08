"""Count adjacent losses of one available deletion in complete binary bands."""
from linear_surplus_budget import surplus
from spoke_cutoff_hierarchy import permits


def census(max_m=10):
    last = 2**(max_m + 1) - 1
    row = [1] + [0] * surplus(last)
    previous = False
    for r in range(1, last + 1):
        for w in range(1, len(row)):
            row[w] += r * row[w - 1]
        if r < 64:
            continue
        m = r.bit_length() - 1
        if r == 2**m:
            previous = False
            drops = []
            misses = 0
        h = surplus(r)
        if not permits(row, r, h, m) or permits(row, r, h, m + 2):
            raise AssertionError((r, m, 'outside the two predicted budgets'))
        passed = permits(row, r, h, m + 1)
        misses += int(not passed)
        if previous and not passed:
            drops.append((r - 1, r))
        previous = passed
        if r == 2**(m + 1) - 1:
            print(f'm={m}, misses={misses}, downward steps={len(drops)}, pairs={drops}')


if __name__ == '__main__':
    census()
