"""All Boolean rules on p, q, diamond p, diamond q.

Recurrence and exclusion arguments are hand proofs. This file only checks
their finite application, including the gap between exact and allowed rows.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

from colour_capacity import ALL, flip, key, verdict
from row_sieve import (EXCLUDED, decision, pair_method, read_code, split_anchor,
                       word_certificate, word_free)

RESULTS = Path(__file__).with_name('results')
FULL = (1 << len(ALL)) - 1


def table(mask):
    return frozenset(r for j, r in enumerate(ALL) if mask >> j & 1)


def index(t):
    return sum(1 << (4*m+h) for m, h in t)


def one_step(t):
    if verdict(t) != 'open':
        return verdict(t)
    if split_anchor(t) is not None or word_free(t):
        return 'free'
    extra = pair_method(t)
    if extra in EXCLUDED:
        return 'zero'
    return 'free' if extra else 'open'


def closure(values):
    # After processing j columns we may delete any subset of the first j bits.
    out = values.copy()
    for j in range(16):
        for m in range(65536):
            if m >> j & 1:
                out[m] = max(out[m], out[m ^ (1 << j)])
    return out


@lru_cache(maxsize=1)
def classify_all():
    # 0 impossible, 1 undecided at unit demand, 2 positive.
    values, prior = [0], [0]
    census, methods = Counter(), Counter()
    rest = []
    for i in range(1, 65536):
        t = table(i)
        result = one_step(t)
        assert result == one_step(flip(t))
        census[result] += 1
        if result == 'open' and key(t) <= key(flip(t)):
            rest.append(key(t))
        stage = verdict(t)
        if stage == 'open' and not split_anchor(t) and not word_free(t):
            methods[pair_method(t)] += 1
            stage = 'free' if word_certificate(dict.fromkeys(t, 1)) else 'open'
        elif stage == 'open':
            stage = 'free'
        prior.append(0 if stage == 'zero' else 1 if stage == 'open' else 2)
        tag, _ = decision(dict.fromkeys(t, 1))
        values.append({'positive': 2, 'zero': 0, 'unknown': 1}[tag])
        if result != 'open':
            assert values[-1] == (0 if result == 'zero' else 2)
    assert census == {'zero': 36593, 'free': 28651, 'singleton': 12, 'open': 279}
    assert len(rest) == 148
    assert Counter(closure(prior)) == {2: 63863, 0: 1636, 1: 37}
    rules = closure(values)
    assert Counter(rules) == {2: 63892, 0: 1644}
    positive, negative = [], []
    for i, value in enumerate(rules):
        assert value == rules[index(flip(table(i)))]
        if value == 2:
            if all(rules[i ^ (1 << j)] == 0 for j in range(16) if i >> j & 1):
                assert values[i] == 2
                positive.append(i)
        elif all(rules[i ^ (1 << j)] == 2 for j in range(16) if not i >> j & 1):
            negative.append(i)
    assert len(positive) == 46 and len(negative) == 29
    # Independent containment check for every rule. Check every exact subset
    # of each maximal exclusion against the exact-support sieve.
    for i in negative:
        j = i
        while j:
            assert values[j] == 0
            j = (j-1) & i
    for i in range(65536):
        assert any(j & i == j for j in positive) == (rules[i] == 2)
        assert any(j & i == i for j in negative) == (rules[i] == 0)
    return census, methods, sorted(rest), positive, negative


def report(positive, negative):
    return (['Minimal recurrent rules'] + sorted(key(table(i)) for i in positive)
            + ['', 'Maximal negligible rules'] + sorted(key(table(i)) for i in negative))


def lookup(code):
    t = read_code(code)
    if not t <= set(ALL):
        raise ValueError('Use four fields with digits 0,1,2,3 or a dash.')
    i = index(t)
    _, _, _, positive, negative = classify_all()
    for j in positive:
        if j & i == j:
            return 'Positive image via ' + key(table(j))
    return 'Probability tends to zero via ' + next(
        key(table(j)) for j in negative if j & i == i)


def growth_checks():
    # Padded forbidden words for the two growing sets. Check the uniform
    # near-overlap gap under loss of a mark and under a change of split.
    for r in range(1, 7):
        side = (1 << r)-1
        words = set(range(side+1)) | {j << r for j in range(side+1)}
        for i in range(2*r):
            changed = sum(w ^ (1 << i) not in words for w in words)
            assert changed * 3 >= len(words)
        for s in range(1, r):
            same = 2*((1 << s)+(1 << (r-s)))-3
            assert same*4 <= 3*len(words)
    # Exact finite counts for all choices of two independent squares,
    # and the reduction using the largest possible Z for a silent X.
    checked = 0
    for n in range(2, 5):
        for x in range(1, n):
            for k in range(1, n-x+1):
                for b in range(k+1):
                    z = k-b
                    outer = sum(bool(w & (((1 << k)-1) << x)) and
                                bool(w & ((1 << (x+z))-1)) for w in range(1 << n))
                    assert outer == (1 << n)-(1 << (n-k))-((1 << b)-1)*(1 << (n-k-x))
                    for i, j in product(range(k+1), repeat=2):
                        if i+j > k:
                            continue
                        p, q = x+i, x+j
                        count = sum(bool(w & ((1 << p)-1)) and
                                    bool(w & (((1 << x)-1) | (((1 << j)-1) << p)))
                                    for w in range(1 << n))
                        assert count == (1 << n)-(1 << (n-p))-(1 << (n-q))+(1 << (n-p-j))
                        checked += 1
    print('Finite exterior counts:', checked)


def conditional_checks():
    # Condition on hitting Q, then impose two choices of D,Z. Count allowed
    # one-row vectors directly. No asymptotic assertion is made here.
    checked = 0
    for k in range(2, 6):
        for t in (1, 2):
            for d in (1, 2):
                for z in range(1, k):
                    # Q occupies the first k coordinates, then F and D, D'.
                    for e in range(d+1):
                        for f in range(min(z, k-z)+1):
                            n = k+t+d+e
                            q = (1 << k)-1
                            marks = ((1 << t)-1) << k
                            pool = ((1 << d)-1) << (k+t)
                            a = (1 << z)-1
                            p = a | marks | pool
                            other = (a << f) | marks | (pool << e)
                            words = [w for w in range(1 << n) if w & q]
                            one = sum(not w & p for w in words)
                            both = sum(not w & (p | other) for w in words)
                            assert one == (1 << (n-t-d-z))-(1 << e)
                            assert both == (1 << (n-t-d-z-e-f))-1
                            assert (p & other).bit_count() == t+d-e+z-f
                            assert sum(bool(w & p) and bool(w & other) for w in words) == (
                                len(words)-2*one+both)
                            checked += 1
    print('Overlapping conditional row counts:', checked)


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    if len(sys.argv) == 3 and sys.argv[1] == '--query':
        print(lookup(sys.argv[2]))
        return
    if len(sys.argv) != 1:
        raise ValueError('Use --query with e.g. 3/02/1/1')
    census, methods, rest, positive, negative = classify_all()
    assert (RESULTS/'two_test_after_rules.txt').read_text().splitlines() == rest
    assert (RESULTS/'two_bit_rules.txt').read_text().splitlines() == report(positive, negative)
    print('Additional cases after anchors:', methods)
    print('Exact supports, arbitrary demands:', census)
    print('Unresolved exact supports up to exchange:', len(rest))
    print('Allowed-row rules: 63892 positive, 1644 negligible, 0 undecided.')
    print('Boundary: 46 minimal positive rules and 29 maximal exclusions.')
    growth_checks()
    conditional_checks()


if __name__ == '__main__':
    main()
