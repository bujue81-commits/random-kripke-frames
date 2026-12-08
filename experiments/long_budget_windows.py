"""Check the long-window formula, including the sharp boundary at core width."""
from collections import Counter
from itertools import product

from irrational_window_scale import band, surplus
from linear_budget_words import exact_budget_flags


def verify(flags):
    size = len(flags)
    low_prefix = flags.index('1')
    high_suffix = size - 1 - flags.rindex('0')
    width = size - low_prefix - high_suffix
    core = flags[low_prefix:size-high_suffix]
    sharp = False
    if core:
        ones = len(core) - len(core.lstrip('1'))
        zeros = len(core) - len(core.rstrip('0'))
        block = '1'*ones + '0'*zeros
        sharp = (low_prefix >= zeros and high_suffix >= ones
                 and core == block * (width // len(block)))
    checked = 0
    for length in range(max(1, width), size + 1):
        counts = Counter(flags[i:i+length] for i in range(size-length+1))
        expected = (size-length+1 - max(0, low_prefix-length)
                    - max(0, high_suffix-length) - int(length == width and sharp))
        if len(counts) != expected:
            raise AssertionError((flags, length, expected, counts))
        mixed = {w: n for w, n in counts.items() if n > 1 and '0' in w and '1' in w}
        boundary = {}
        if sharp and length == width:
            boundary[('0'*zeros + '1'*ones) * (width // len(block))] = 2
        if mixed != boundary:
            raise AssertionError((flags, length, mixed, boundary))
        checked += 1
    return checked


if __name__ == '__main__':
    checks = 0
    for n in range(2, 13):
        for bits in product('01', repeat=n):
            if '0' in bits and '1' in bits:
                checks += verify(''.join(bits))
    print('Exhaustive finite word/length checks:', checks)
    start, stop = band(16)
    flags = exact_budget_flags(start, stop, 16, surplus)
    print('Golden band:', (start, stop-1), 'lengths checked:', verify(flags))
    for length in (4, 5, 106, 398, 399, 508):
        print(length, len({flags[i:i+length] for i in range(len(flags)-length+1)}))
