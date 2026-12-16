"""Six-point targets with B and C missing each other, fair model with loops."""
import csv
from collections import Counter
from itertools import combinations, permutations, product
from math import exp, expm1, fsum, lgamma, log, log1p, pi, sqrt
from statistics import NormalDist

from six_point_chain import DATA, has_zero_image
from six_point_splits import canonical


def generate():
    for alpha,i,j,beta,gamma in product('01',repeat=5):
        rows = (alpha+i+j, beta+'10', gamma+'01', '001', '011', '111')
        yield canonical([list(map(int,r+'111')) for r in rows]), rows[:3]


def recover(key):
    for order in permutations(range(5)):
        a,b,c,d,e = [''.join(key[5*r+s] for s in order) for r in order]
        if (a[3:]=='11' and b[1:]=='1011' and c[1:]=='0111'
                and d=='00111' and e=='01111'):
            yield a[:3],b[:3],c[:3]


def classify(a,b,c):
    if a[1:] != '11':
        return 'zero'
    return 'one' if b[0] == c[0] == '1' else 'oscillates'


def intensity(z):
    return exp(-z*z)*NormalDist().cdf(z)/(2*pi)


def peak():
    lo,hi = 0.,1.
    normal = NormalDist()
    for _ in range(60):
        z = (lo+hi)/2
        if normal.pdf(z) > 2*z*normal.cdf(z):
            lo = z
        else:
            hi = z
    return z, -expm1(-intensity(z))


def log_miss_all(n, denominator):
    # n log(1-1/denominator), including denominators beyond float range.
    p = 1/denominator
    return (n/denominator)*(log1p(-p)/p if p else -1.)


def witness_means(s,z):
    """Finite marked-witness means, not the probability of existence."""
    scale = 1 << s
    num,den = (s+z*sqrt(s)).as_integer_ratio()
    n = (num*scale)//den
    outside = n-2*s
    # (n)_{2s} 2^(-2s^2) / ((s-1)! s!), times hit constraints.
    base_log = (2*s*log(n/scale)+fsum(log1p(-i/n) for i in range(2*s))
                -lgamma(s)-lgamma(s+1)+log_miss_all(s,scale//2)
                +log_miss_all(s+1+2*outside,scale))
    # M ~ Bin(n-2s, 1/(2^s-1)). Build the lower tail in log scale.
    p0 = log_miss_all(outside,scale-1)
    mu = outside/(scale-2)
    below = []
    correction = 0.
    for m in range(s):
        below.append(exp(p0+m*log(mu)-lgamma(m+1)+correction))
        correction += log1p(-m/outside)
    return exp(base_log), exp(base_log)*(1-fsum(below))


def check_profile():
    z,prob = peak()
    assert .08596 < prob < .08597
    rows = []
    for s in (32,128,512,2048,8192):
        for x in (-1.,0.,z,1.):
            base,cut = witness_means(s,x)
            limit = intensity(x)
            assert 0 < cut <= base
            if s==8192:
                assert abs(cut-limit)<.001
            rows.append([s]+[f'{y:.10f}' for y in (x,base,cut,limit)])
    with (DATA/'six_point_mutual_means.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('s','z','base_mean','mean_M_ge_s','limiting_mean'))
        writer.writerows(rows)
    print('Peak z, limiting probability:',z,prob)


def check_marked_blocks():
    # Brute force all 2^16 internal matrices at s=2: x=0, B={1}, C={2,3}.
    counts = Counter()
    for rows in product(range(16),repeat=4):
        if not (rows[0]&2 and rows[0]&12 and rows[1]&2 and not rows[1]&12):
            continue
        if any(r&2 or not r&12 for r in rows[2:]) or (rows[2]^rows[3])&1:
            continue
        counts[rows[0]&1,rows[1]&1,rows[2]&1] += 1
    assert counts == {k:27 for k in product(range(2), repeat=3)}
    for s in range(2,10):
        # Low s bits are x,B; high s bits are C.
        scale = 1 << s
        allowed = [r for r in range(scale**2) if r//scale and r%scale!=1]
        assert len(allowed) == (scale-1)**2
        assert sum(r%scale==0 for r in allowed) == scale-1
    for t in (.8,1.6):
        assert 3+2*log(2*t)+log(t)-3*t > .98
    assert .03*log(2)+.99*log(.75)<0


def fixed_bits(x,b,c):
    # Coordinates specified individually, ignoring nonempty hit constraints.
    return ({(v,x) for v in b|c|{x}} | set(product(b,c)) | set(product(c,b)))


def check_near_overlap():
    checked = 0
    for s in range(2,6):
        old = set(range(2*s))
        b,c = set(range(1,s)), set(range(s,2*s))
        first = fixed_bits(0,b,c)
        for k in range(min(2,s-2)+1):
            fresh = set(range(2*s,2*s+k))
            for removed in combinations(old,k):
                support = (old-set(removed)) | fresh
                for x in support:
                    for new_b in combinations(support-{x},s-1):
                        bb = set(new_b)
                        cc = support-bb-{x}
                        f = sum(min(len(g&bb),len(g&cc)) for g in (b,c))
                        delta = fixed_bits(x,bb,cc)-first
                        cross = sum((i in fresh) != (j in fresh) for i,j in delta)
                        assert cross >= 2*k*(s-1-k)
                        assert len(delta)-cross >= f*(s-k-2)
                        if k==f==0:
                            if x:
                                assert len(delta) >= s-2
                            else:
                                assert (bb,cc)==(b,c)
                        checked += 1
    print('Near-overlap assignments checked:',checked)


def run():
    check_marked_blocks()
    check_near_overlap()
    check_profile()
    pending = set((DATA/'six_point_after_triple_miss.txt').read_text().splitlines())
    with (DATA/'minimal_zero_through_five.csv').open() as f:
        minimal = {r['peripheral_bits'] for r in csv.DictReader(f)}
    codes = dict(generate())
    assert len(codes)==32 and codes.keys()<=pending
    for key in pending:
        assert list(recover(key)) == ([codes[key]] if key in codes else [])
    rows = []
    for key,params in sorted(codes.items()):
        assert not has_zero_image(key,minimal)
        rows.append((key,*params,classify(*params)))
    counts = Counter(r[-1] for r in rows)
    assert counts=={'one':2,'zero':24,'oscillates':6}
    rest = sorted(pending-codes.keys())
    assert len(rest)==334
    assert Counter(sum('0' in k[i::5] for i in range(5)) for k in rest)=={3:77,4:257}
    with (DATA/'six_point_mutual.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('code','A','B','C','limit'))
        writer.writerows(rows)
    (DATA/'six_point_after_mutual.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print(counts,'remaining',len(rest))


if __name__=='__main__':
    run()
