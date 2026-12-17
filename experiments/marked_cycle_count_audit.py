"""Independent integer checks for marked-cycle orbit counts, then a scale diagnostic.

No Monte Carlo. The integer checks count pairs (source relation, labelled map)
for fixed fibre sizes; they do not compute finite probabilities of existence.
"""
import csv
from collections import Counter
from itertools import permutations
from math import comb, exp, expm1, factorial, fsum, lgamma, log, log1p, pi, prod, sqrt
from pathlib import Path

from marked_cycles import automorphisms, order, target


def orbit_size(frame, t):
    """Full automorphism order from the non-universal columns, small orders only."""
    # A column receiving every arrow cannot be interchanged with an internal one.
    n = len(frame)
    solid = (1 << n)-1
    for row in frame:
        solid &= row
    assert solid == (1 << n)-(1 << t)
    # The external rows are distinct so a core permutation has at most one lift.
    low = (1 << t)-1
    outside = {x & low for x in frame[t:]}
    assert len(outside)==n-t
    good = 0
    for p in permutations(range(t)):
        def image(x):
            return sum(((x >> i) & 1) << p[i] for i in range(t))
        if all(image(frame[i]) == frame[p[i]] & low for i in range(t)):
            good += {image(x) for x in outside} == outside
    return good


def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first,count-1):
            yield (first,)+rest


def direct(frame, k, r, s, n):
    """Count exactly by the target row matrix, summing all outside size profiles."""
    core = (1,)*k + (s-k,)*(r-1) + (s,)
    u = 1 << k
    d = (r-1)*(u-1)
    total = actual = cases = 0
    for extras in compositions(n-sum(core)-d,u+d):
        sizes = core + extras[:u] + tuple(1+x for x in extras[u:])
        if max(sizes[-d:]) > 2*s:
            continue
        cases += 1
        ways = factorial(n)//prod(factorial(x) for x in sizes)
        # Each required nonempty row block has 2^width - 1 choices.
        # U columns are initially unconstrained, even for the empty U fibres.
        ucols = range(k+r,k+r+u)
        ways *= 1 << (n*sum(sizes[j] for j in ucols))
        for row, repeat in zip(frame,sizes):
            if repeat:
                ways *= prod((1 << width)-1 for j,width in enumerate(sizes)
                             if j not in ucols and row & (1 << j))**repeat
        total += ways
        if min(extras[:u])>0:
            actual += (ways >> (n*sum(extras[:u]))) * prod(
                ((1 << x)-1)**n for x in extras[:u])
    return total,actual,cases


def collapsed(k,r,s,n):
    """Same integer count by expanding only the rare groups, merging U masks."""
    b = [s-k]*(r-1)+[s]
    u = 1 << k
    m = (r-1)*(u-1)
    t = sum(b)+k
    N = n-t
    # Choose core fibres. Multiply by the number of legal internal matrices.
    base = factorial(n)//(factorial(N)*prod(factorial(x) for x in b))
    base *= prod(((1 << x)-1)**(t-b[i-1]) for i,x in enumerate(b))
    bulk = u*prod((1 << x)-1 for x in b)
    rare = bulk//(u*((1 << (s-k))-1))
    # Convolve the m labels, choosing rows without replacement.
    states = {N:1}
    for _ in range(m):
        nxt = Counter()
        for free, weight in states.items():
            for size in range(1,min(free,2*s)+1):
                nxt[free-size] += (weight * comb(free,size) * rare**size
                                   * ((1 << size)-1)**n)
        states = nxt
    return base*sum(weight*(bulk*(1 << n))**free for free,weight in states.items())


def check_exact():
    cases = tests = 0
    for J,r in [((0,),2),((1,),2),((0,),3),((0,0),2),(order(2),2),
                ((1,2),3),(order(2),4),((0,0,0),2)]:
        k = len(J)
        g = automorphisms(J)
        frame = target(J,r)
        assert orbit_size(frame,k+r)==g
        for s in (k+1,k+2):
            t = r*s-(r-2)*k
            m = (r-1)*((1 << k)-1)
            for extra in sorted({0,2, (1 << k) if k<=2 else 1}):
                n = t+m+extra
                total,real,count = direct(frame,k,r,s,n)
                assert total == collapsed(k,r,s,n) > 0
                assert total%g == real%g == 0
                assert (real>0) == (extra >= (1 << k))
                assert real < total
                cases += count
                tests += 1
    print('Exact integer matches:',tests,'size profiles:',cases)


def single_gate(s):
    """For n=s*2^s evaluate E[(1-2^-Y)^n; Y<=2s], Y ~ Pois(s).
    Sum probabilities by recurrence about the mode, avoiding enormous n.
    """
    mode = exp(-s+s*log(s)-lgamma(s+1))
    values = []
    def term(y,prob):
        if y < s-12:
            return 0.  # relative exponent below -4096*s
        q = 2.**(-y)
        correction = log1p(-q)/q if q else -1.
        return prob*exp(s*2.**(s-y)*correction)
    p = mode
    for y in range(s,0,-1):
        values.append(term(y,p))
        p *= y/s
    p = mode
    for y in range(s+1,2*s+1):
        p *= s/y
        values.append(term(y,p))
    return fsum(values)


def diagnostic():
    # k=r=2, J a strict order, z=0. All columns are analytic approximations.
    rows = []
    for s in (32,128,512,2048,8192,32768,131072,524288):
        gate = single_gate(s)
        H = s/(16*pi)
        log_mu = (2*log(s)+sum(-s+b*log(s)-lgamma(b+1) for b in (s-2,s))
                  +3*log(gate))
        mu = exp(log_mu)
        scale = (.5-gate)*sqrt(2*pi*s)/(log(s)/log(2))
        rows.append([s]+[f'{v:.10g}' for v in (gate,H,mu,(H-mu)/sqrt(H),scale)])
    assert all(float(a[4]) < float(b[4]) for a,b in zip(rows,rows[1:]))
    assert abs(scale-1)<.1
    assert .9 < mu/H < 1 and (H-mu)/sqrt(H)>5
    path = Path(__file__).parent/'results'/'marked_cycle_count_shift.csv'
    with path.open('w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(('s','single_gate','H','mu','gap_in_sqrt_H','scaled_gate_loss'))
        w.writerows(rows)
    print('Count shift at largest scale:',rows[-1])


if __name__ == '__main__':
    check_exact()
    diagnostic()
