"""Standalone finite referee check. Standard library only, no project imports."""
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
import csv


def subsets(s):
    for n in range(len(s)+1):
        for part in combinations(s, n):
            yield frozenset(part)


def code(vertices, missing):
    return min(''.join('0' if (i,j) in missing else '1' for i in order for j in order)
               for order in permutations(vertices))


def exceptions():
    out = {}
    def add(labels, arrows, value='one'):
        key = code(labels, {tuple(pair) for pair in arrows.split()})
        if key in out or any(len(p)!=2 or not set(p)<=set(labels) for p in arrows.split()):
            raise ValueError((key, arrows))
        out[key] = value
    add('ABC','AA BA CB')
    add('ABC','AA BA BC')
    for arrows in (
        'AA BA CB DB', 'AA BA CB', 'AA BA CB DC', 'AA BA CC DC',
        'AA BA BC DB', 'AA BA BC DB CB', 'AA AB CA DC',
        'VV TV RR DR VR', 'VV TV RR DR RT', 'VV TV RR DR TR',
        'AA BA BC CD', 'AA BA CB CD', 'AB AC BD DB', 'AB BA CA DC',
        'AA BA BC', 'AA AB CA CD', 'AA BA BC DC',
        'AA AB CA CB DB', 'AA AB CA CB DB BB'):
        add('VTRD' if arrows.startswith('VV') else 'ABCD', arrows)
    add('ABCD','AA BA BC BD','zero')
    add('VRTD','VV RV TR DR VT','zero')
    for i,j in product(range(2),repeat=2):
        add('VRTD','VV RV TV TR DR'+(' VR' if not i else '')+
            (' RR' if not j else ''),'oscillates')
    return out


def images(P, M, table):
    # Centre is -1. Missing a quotient block means missing every vertex in it.
    for k in range(1,len(P)):
        for f in product(range(-1,k),repeat=len(P)):
            if not set(range(k)) <= set(f):
                continue
            blocks = [{i for i in P if f[i]==j} for j in range(k)]
            rows = {-1: set()}
            for i in P:
                row = {j for j in range(k) if blocks[j]<=M[i]}
                if rows.setdefault(f[i],row) != row:
                    break
            else:
                Q = {(i,j) for i in range(k) for j in rows[i]}
                if table[code(range(k),Q)]=='zero':
                    return True
    return False


def rule(P, M, table):
    incoming = {j:{i for i in P if j in M[i]} for j in P}
    protected = P-set().union(*(M[i] for i in P if not incoming[i] and len(M[i])==1))
    if P==protected and all(len(M[i])+len(incoming[i])>=2 for i in P):
        return 'zero'
    if any(sum(len(M[i]&S) for i in S)>len(S) for S in subsets(protected)):
        return 'zero'
    for a,b in permutations(P,2):
        if {a,b}<=incoming[b] and incoming[b]<=incoming[a]&M[a]:
            return 'zero'
    for a,b,c in permutations(P,3):
        if not incoming[a]|incoming[c] <= {a,b,c}:
            continue
        if a in M[a] and b in incoming[c] and {b,c}<=M[a]|incoming[a]:
            return 'zero'
        if a in M[a] and a in M[c] and b in M[c] and c in M[b] and b not in M[a]:
            return 'zero'
    for S in subsets(P):
        if not S or any(len(M[i]&S)!=1 for i in S) or any(len(incoming[i]&S)!=1 for i in S):
            continue
        E = {i for i in P-S if len(M[i]&S)==1 and not incoming[i]&S}
        if all(i in M[i] for i in E) and len(set().union(*(M[i]&S for i in E)))==len(E):
            return 'zero'
    if images(P,M,table):
        return 'zero'
    for S in subsets(P):
        U = P-S
        # Every nonempty induced subgraph of a forest has fewer edges than vertices.
        if any(sum(len(M[i]&T) for i in T)>=len(T) for T in subsets(U) if T):
            continue
        signatures = {frozenset()} | {frozenset(M[i]) for i in U if not incoming[i] and M[i]<=S}
        if len(signatures)==2**len(S):
            return 'one'


def run():
    table = {'':'one'}
    special = exceptions()
    for n in range(1,5):
        P = set(range(n))
        pairs = list(product(range(n),repeat=2))
        seen = set()
        counts = Counter()
        for bits in product((0,1),repeat=n*n):
            edges = frozenset(pair for pair,bit in zip(pairs,bits) if bit)
            if edges in seen:
                continue
            for p in permutations(P):
                seen.add(frozenset((p[i],p[j]) for i,j in edges))
            key = code(P,edges)
            result = rule(P,{i:{j for j in P if (i,j) in edges} for i in P},table)
            assert (result is None)==(key in special), (key,result)
            result = result or special[key]
            table[key] = result
            counts[result]+=1
        print(n+1, len(seen), counts)
    assert len(table)==3161 and len(special)==27
    with (Path(__file__).parent/'results'/'five_point_fair.csv').open() as f:
        reference = {r['peripheral_bits']:r['limit'] for r in csv.DictReader(f)}
    assert reference=={k:v for k,v in table.items() if len(k)==16}
    print('Matched every five-point verdict.')


if __name__ == '__main__':
    run()
