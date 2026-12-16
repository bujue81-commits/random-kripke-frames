"""Finite checks for marked cycles. Python 3.11+, standard library only."""
import csv
from collections import Counter
from itertools import permutations, product
from math import exp, expm1, fsum, lgamma, log, log1p, pi
from pathlib import Path
from statistics import NormalDist

DATA = Path(__file__).parent / 'results'
NORMAL = NormalDist()


def order(k):
    """Strict total order, encoded by k row masks (low bit first)."""
    return tuple((1 << i)-1 for i in range(k))


def target(mark_rows, r):
    """Return row masks in order: marks, groups, full profiles, single misses."""
    k = len(mark_rows)
    assert k >= 1 and r >= 2
    top = (1 << k)-1
    assert all(0 <= row <= top for row in mark_rows)
    core = ((1 << r)-1) << k
    rows = [row | core for row in mark_rows]
    rows += [core ^ (1 << (k+(i+1) % r)) for i in range(r)]
    rows += [core | mask for mask in range(top+1)]
    for i in range(r-1):
        rows += [(core ^ (1 << (k+i))) | mask for mask in range(top)]
    assert len(rows) == r*(1 << k)+k+1
    universal = (1 << len(rows))-(1 << (k+r))
    return tuple(row | universal for row in rows)


def permute(rows, p):
    return tuple(sum(((rows[i] >> j) & 1) << h for h,j in enumerate(p)) for i in p)


def automorphisms(rows):
    return sum(permute(rows,p) == rows for p in permutations(range(len(rows))))


def peak(k, aut=1):
    """Maximum of the limiting probability at r=2k."""
    m = (2*k-1)*((1 << k)-1)
    lo, hi = 0., float(k+2)
    for _ in range(80):
        z = (lo+hi)/2
        if m*NORMAL.pdf(z) > 2*k*z*NORMAL.cdf(z):
            lo = z
        else:
            hi = z
    log_h = -k*log(2*pi)-log(aut)-k*z*z+m*log(NORMAL.cdf(z))
    return z, -expm1(-exp(log_h))


def external_counts(k,r,b):
    """Exact integer counts of outside row patterns with fixed marker bits."""
    all_hit = [2**x-1 for x in b]
    full = 1
    for x in all_hit:
        full *= x
    return ((1 << k)*full,
            [full//x for x in all_hit[:-1] for _ in range((1 << k)-1)])


def check_rows():
    # Collapse each nonempty bit block to one hit bit, then compare against
    # actual target rows. Small groups need not have equal sizes.
    for k,r,b in [(1,2,[2,3]), (2,3,[2,3,2]), (3,4,[2,1,2,3])]:
        frame = target(order(k),r)
        ext = [row % (1 << (k+r)) for row in frame[k+r:]]
        assert len(ext) == len(set(ext))
        counts = Counter()
        for bits in range(1 << (k+sum(b))):
            image = bits % (1 << k)
            pos = k
            for j,size in enumerate(b):
                if (bits >> pos) % (1 << size):
                    image |= 1 << (k+j)
                pos += size
            counts[image] += 1
        full,miss = external_counts(k,r,b)
        assert sum(counts[x] for x in ext[:1 << k]) == full
        assert [counts[x] for x in ext[1 << k:]] == miss
    for loop in (0,1):
        rows = target((loop,),2)
        signatures = [''.join(str((x >> j) & 1) for j in range(6)) for x in rows]
        assert signatures == [f'{loop}11111','010111','001111','011111','111111','001111']


def check_algebra():
    tested = 0
    for k in range(1,5):
        for r in range(2,7):
            for b in product((1,2,4),repeat=r):
                t = [x+k for x in b[:-1]]+[b[-1]]
                fixed = sum(b[i-1]*b[i] for i in range(r))+k*sum(b)+k*k
                assert fixed == sum(b[i-1]*t[i] for i in range(r))+k*t[-2]
                tested += 1
            s = k+5
            b = [s-k]*(r-1)+[s]
            assert sum(b[i-1]*b[i] for i in range(r))+k*sum(b)+k*k == s*(k+sum(b))
    print('Checked internal exponents:',tested)


def check_orbits():
    for k in range(1,6):
        assert automorphisms(order(k)) == 1
    assert automorphisms((0,0,0,0)) == 24
    # All labelled marker relations for k<=3, loops included.
    for k in range(1,4):
        perms = list(permutations(range(k)))
        orbits = Counter()
        for g in product(range(1 << k),repeat=k):
            orbits[min(permute(g,p) for p in perms)] += 1
        assert all(size*automorphisms(g)==len(perms) for g,size in orbits.items())
        assert len(orbits)==(2,10,104)[k-1]
    # A relabeling carrying all directed cycle edges to edges is a rotation.
    # The unique larger group fixes that rotation.
    for r in range(2,9):
        good = [p for p in permutations(range(r))
                if all(p[(i+1)%r]==(p[i]+1)%r for i in range(r))]
        assert len(good)==r and [p for p in good if p[-1]==r-1]==[tuple(range(r))]


def check_intersections():
    # Enumerate all contingency tables with row/column capacities s.
    # Count shared directed edges directly on their labelled vertices.
    checked = 0
    for r,h,s in ((2,2,4),(2,3,3),(3,2,3),(3,3,2),(3,4,1),(4,4,1)):
        possible = [row for row in product(range(s+1),repeat=h) if sum(row)<=s]
        saturated = 0
        for u in product(possible,repeat=r):
            if any(sum(col)>s for col in zip(*u)):
                continue
            pts = [(i,j) for i in range(r) for j in range(h) for _ in range(u[i][j])]
            if not pts:
                continue
            shared = sum((ii-i)%r == 1 and (jj-j)%h == 1
                         for i,j in pts for ii,jj in pts)
            loss = s*len(pts)-shared
            rhs = sum(2*u[i][j]*(s-u[i][j])+(u[i][j]-u[(i+1)%r][(j+1)%h])**2
                      for i in range(r) for j in range(h))
            assert 2*loss==rhs
            if loss==0:
                saturated += 1
                assert r==h and len(pts)==r*s and len({(i-j)%r for i,j in pts})==1
            checked += 1
        assert saturated == (r if r==h else 0)
    print('Checked overlap matrices:',checked)


def scaled_base_log(k,r,s):
    """Log of exact base mean / leading term, n=s*2^s, rigid markers.
    Work in log scale. q=2^-s is representable for the tested s<=512.
    No threshold or existence approximation enters the numerator.
    """
    b = [s-k]*(r-1)+[s]
    size = sum(b)+k
    n = s << s
    miss = [2.**(-x) for x in b]
    # Outside: all groups hit, or exactly one short group missed and
    # the marker mask is not all ones.
    log_g = (fsum(log1p(-u) for u in miss)
             +log1p((1-2.**(-k))*fsum(u/(1-u) for u in miss[:-1])))
    value = (size*log(s)+fsum(log1p(-i/n) for i in range(size))
             -fsum(lgamma(x+1) for x in b)
             +fsum((size-b[i-1])*log1p(-u) for i,u in enumerate(miss))
             +(n-size)*log_g)
    return value-(k-r/2)*log(s)+(r/2)*log(2*pi)


def run():
    check_rows()
    check_algebra()
    check_orbits()
    check_intersections()
    from six_point_mutual import peak as six_peak, witness_means
    assert abs(peak(1)[1]-six_peak()[1])<1e-13
    for s in (32,128,512):
        assert abs(exp(scaled_base_log(1,2,s))/(2*pi)-witness_means(s,0)[0]) < 1e-10
    for k in range(1,6):
        for r in {2,2*k,2*k+1}:
            errors = [abs(scaled_base_log(k,r,s)) for s in (64,128,256,512)]
            assert all(x>y for x,y in zip(errors,errors[1:]))
            assert errors[-1] < .25
    rows = []
    last = 1.
    for k in range(1,13):
        z,p = peak(k)
        assert 0 < p < last
        last = p
        rows.append((k,2*k,2*k*(1 << k)+k+1,(2*k-1)*((1 << k)-1),
                     f'{z:.10f}',f'{p:.12g}'))
    with (DATA/'marked_cycle_peaks.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('k','r','vertices','thresholds','z_peak','limsup'))
        writer.writerows(rows)
    print('Rigid examples:',rows[:3])


if __name__=='__main__':
    run()
