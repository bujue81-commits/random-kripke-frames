"""Remove duplicate universal centres and check the private-row lemma."""
import csv
from itertools import combinations, permutations
from pathlib import Path

DATA = Path(__file__).parent / 'results'


def check_private_rows(n=4):
    # All possible columns are available. A minimal family has distinct
    # nonempty columns, each with a private row. Check every such family.
    checked = 0
    for size in range(1, n+1):
        for cols in combinations(range(1, 1 << n), size):
            private = []
            for i, c in enumerate(cols):
                for j, other in enumerate(cols):
                    if i != j:
                        c &= ~other
                if not c:
                    break
                private.append(c & -c)
            else:
                assert len(set(private)) == size
                cut = size//2
                assert all(not (r & c) for r in private[:cut] for c in cols[cut:])
                checked += 1
    print('Minimal families on four rows:', checked)


def reductions(code):
    for i in range(5):
        if code[i::5] == code[5*i:5*i+5] == '11111':
            yield min(''.join(code[5*a+b] for a in p for b in p)
                      for p in permutations(set(range(5))-{i}))


def run():
    check_private_rows()
    with (DATA/'five_point_fair.csv').open() as f:
        limits = {r['peripheral_bits']:r['limit'] for r in csv.DictReader(f)}
    pending = (DATA/'six_point_after_splits.txt').read_text().splitlines()
    rows, rest = [], []
    for code in pending:
        keys = set(reductions(code))
        if not keys:
            rest.append(code)
            continue
        assert len(keys) == 1
        key = keys.pop()
        rows.append((code, key, limits[key]))
    assert len(rows) == 19 and all(r[-1]=='one' for r in rows)
    assert len(rest) == 517 and len(set(pending)) == 536
    with (DATA/'six_point_centres.csv').open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(('peripheral_bits','quotient','limit'))
        writer.writerows(rows)
    (DATA/'six_point_after_centres.txt').write_bytes(
        ''.join(k+'\n' for k in rest).encode('ascii'))
    print('Duplicate centre:', len(rows), 'one. Remaining:', len(rest))


if __name__ == '__main__':
    run()
