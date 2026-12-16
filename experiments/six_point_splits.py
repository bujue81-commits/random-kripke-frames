"""Classify the residual six-point targets with an oscillating five-point quotient."""
import csv
from collections import Counter
from itertools import permutations, product, combinations
from pathlib import Path

DATA = Path(__file__).parent/'results'
LABELS = 'VRTDU'


def canonical(M):
    n = len(M)
    # Use an arbitrary universal centre, since all centres are interchangeable.
    u = next(i for i in range(n) if all(M[i][j] and M[j][i] for j in range(n)))
    return min(''.join(str(M[i][j]) for i in order for j in order)
               for order in permutations(set(range(n))-{u}))


def base(i,j):
    return [[int(x) for x in row] for row in
            (f'0{i}111',f'0{j}111','00111','10111','11111')]


def generate():
    for i,j in product(range(2),repeat=2):
        M = base(i,j)
        for split in 'TDU':
            cases = ['', 'R'] if split=='T' else ['', 'R','V','VR','T','RT']
            if split=='U' and j:
                cases.append('RX')
            for omit in cases:
                labels = list(range(5))+[LABELS.index(split)]
                G = [[M[a][b] for b in labels] for a in labels]
                for letter in omit:
                    G[(LABELS+'X').index(letter)][5] = 0
                result = 'oscillates' if split!='T' and omit in ('','R','V') else 'zero'
                yield canonical(G), canonical(M), i, j, split, omit or '-', result


def five_images(code):
    # Test each possible pair identification by comparing successor images.
    G = [[1]*6]+[[1,*map(int,code[i:i+5])] for i in range(0,25,5)]
    for a,b in combinations(range(6),2):
        blocks = [[v] if v!=a else [a,b] for v in range(6) if v!=b]
        def signature(v):
            return [int(any(G[v][w] for w in B)) for B in blocks]
        if signature(a)==signature(b):
            yield canonical([signature(B[0]) for B in blocks])


def check_blocks():
    # Bit zero is the mark. Outside rows cannot have pattern 1.
    for s in range(2, 7):
        m = 1 << s
        rows = [r for r in range(m) if r != 1]
        assert Counter(r & 1 for r in rows if r) == {0:m//2-1, 1:m//2-1}
        # Independently expose the V-to-outside column.
        for bit in (0, 1):
            pool = [c for r in rows if r and (r & 1) == bit for c in range(m//2)]
            assert pool.count(0)*m == 2*len(pool)
        if s <= 4:
            missed = 0
            for block in product(rows, repeat=s-1):
                covered = 0
                for row in block:
                    covered |= row
                missed += covered != m-1
            assert missed <= 2*s*m**(s-2)
    print("Checked conditional pools s=2..6 and cross blocks s=2..4")


def run():
    check_blocks()
    pending = set((DATA/'six_point_open.txt').read_text().splitlines())
    with (DATA/'five_point_fair.csv').open() as f:
        osc = {r['peripheral_bits'] for r in csv.DictReader(f) if r['limit']=='oscillates'}
    rows = sorted(generate())
    keys = {row[0] for row in rows}
    assert len(keys)==len(rows)==58 and keys<=pending
    found = {key: [q for q in five_images(key) if q in osc] for key in pending}
    assert {k for k in pending if found[k]} == keys
    assert all(found[k]==[q] for k,q,*_ in rows)
    counts = Counter(row[-1] for row in rows)
    assert counts == {'zero':34, 'oscillates':24}
    assert Counter(2 if row[5]=='V' else 1 for row in rows
                   if row[-1]=='oscillates') == {1:16, 2:8}
    with (DATA/'six_point_splits.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('peripheral_bits','quotient','i','j','split','miss_new','limit'))
        writer.writerows(rows)
    (DATA/'six_point_after_splits.txt').write_bytes(
        ''.join(k+'\n' for k in sorted(pending-keys)).encode('ascii'))
    print('Pair identifications:',len(pending)*15,'matches:',len(keys),counts)
    print('Remaining:',len(pending-keys))


if __name__=='__main__':
    run()
