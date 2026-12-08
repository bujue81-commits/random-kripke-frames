"""Compare the full window-complexity formula to direct string enumeration."""
from math import gcd

from linear_budget_words import exact_budget_flags, half_surplus_band


def verify(flags, numerator, d, start=0):
    n = len(flags)
    switches = []
    for phase in range(d):
        residue = next(j for j in range(d) if numerator*(start+j) % d == phase)
        group = flags[residue::d]
        first = group.index('1')
        if first == 0 or group != '0'*first + '1'*(len(group)-first):
            raise AssertionError(('incomplete switch', phase))
        switches.append(residue + d*first)
    gaps = [b-a for a, b in zip(switches, switches[1:])]
    if any(g <= d for g in gaps):
        raise AssertionError(('switch order or separation', gaps))
    prefix = flags.index('1')
    suffix = n - flags.rindex('0') - 1
    spans = [prefix, suffix, *gaps]
    if min(prefix, suffix) < d:
        raise AssertionError('constant endpoints too short')
    profile = {}
    for length in range(d, n+1):
        expected = n-length+1 - sum(max(0, span-length) for span in spans)
        actual = len({flags[i:i+length] for i in range(n-length+1)})
        if actual != expected:
            raise AssertionError((length, actual, expected))
        profile[length] = actual
    return [start+s for s in switches], spans, profile


def synthetic_checks():
    count = 0
    for d in range(1, 9):
        for p in range(1, d+1):
            if gcd(p, d) != 1:
                continue
            for scale in (1, 2, 4):
                switches = []
                lower = 3*d + scale
                for a in range(d):
                    hit = next(i for i in range(lower, lower+d) if p*i % d == a)
                    switches.append(hit)
                    lower = hit + d + 1 + scale*(1 + a % 3)
                flags = ''.join('1' if i >= switches[p*i % d] else '0'
                                for i in range(switches[-1]+3*d+scale))
                _, _, profile = verify(flags, p, d)
                count += len(profile)
    print('Synthetic exact window counts:', count)


if __name__ == '__main__':
    synthetic_checks()
    start, stop = half_surplus_band(13)
    flags = exact_budget_flags(start, stop, 13, lambda r: r//2)
    switches, spans, profile = verify(flags, 1, 2, start)
    print('Band, switches, prefix/suffix/gaps:', (start, stop-1), switches, spans)
    print('Exact lengths checked:', len(profile))
    print('Selected counts:', [(n, profile[n]) for n in (2, 4, 10, 20, 100, 200, 750, 799)])
