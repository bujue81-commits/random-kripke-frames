"""Rebuild the fair six-point tables and check every residual partition."""
import csv
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE/'results'
STAGES = ('splits', 'centres', 'two_columns', 'marked_third', 'chain', 'fork', 'joint_miss', 'triple_miss', 'mutual', 'mark')


def read_codes(stem):
    codes = (DATA/f'six_point_{stem}.txt').read_text().splitlines()
    assert len(codes) == len(set(codes))
    assert all(len(k)==25 and set(k) <= {'0','1'} for k in codes)
    return set(codes)


def audit():
    initial = pending = read_codes('open')
    assert len(initial)==594
    classified = {}
    for stage in STAGES:
        before = pending
        pending = read_codes('after_'+stage)
        assert pending < before
        with (DATA/f'six_point_{stage}.csv').open() as f:
            for row in csv.DictReader(f):
                key = row.get('code') or row['peripheral_bits']
                if row.get('stage') == 'earlier':
                    assert key not in initial
                    continue
                if row.get('stage') == 'splits':
                    assert classified[key] == (row['limit'],'splits')
                    continue
                assert key in before-pending and key not in classified
                if stage in ('two_columns','marked_third'):
                    limit = 'one'
                else:
                    limit = row['limit']
                classified[key] = (limit,stage)
        assert set(classified) == initial-pending
    totals = Counter(zero=290920, one=454, open=len(pending))
    totals.update(limit for limit,stage in classified.values())
    assert totals == {'zero':291076, 'one':547, 'oscillates':30, 'open':315}
    assert sum(totals.values()) == 291968
    with (DATA/'six_point_followup.csv').open('w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(('peripheral_bits','limit','stage'))
        for k in sorted(initial):
            w.writerow((k,*classified.get(k,('open',''))))
    print('Six-point fair model:',dict(totals))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for name in ('coverage', 'crosscheck', *STAGES):
        subprocess.run([sys.executable, str(HERE/f'six_point_{name}.py')], check=True)
    audit()
