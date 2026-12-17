"""Build the Std-only modules, audit dependencies, then run finite checks."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    'RandomKripke.InvisibleEdge',
    'RandomKripke.CycleSeparator',
    'RandomKripke.FairTwoSteps',
    'RandomKripke.CountableImages',
    'RandomKripke.NoncentralLimit',
    'RandomKripke.GrowingTargets',
    'RandomKripke.ExplicitFrame',
    'RandomKripke.CentreTransfer',
    'RandomKripke.RectangleCover',
    'RandomKripke.StarDeletion',
    'RandomKripke.SignedTests',
    'RandomKripke.RootedTests',
    'RandomKripke.AnchorProbability',
]


def check_lean():
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        names = []
        for module in MODULES:
            path = Path(*module.split('.')).with_suffix('.lean')
            src = (ROOT / path).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|admit|sorryAx|axiom)\b', src):
                raise ValueError(f"Unexpected token in {path}")
            names.extend(re.findall(r"(?m)^theorem\s+([A-Za-z_][A-Za-z_0-9']*)\b", src))
            obj = (Path(tmp) / path).with_suffix('.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(['lean', '-o', str(obj), str(path)], cwd=ROOT,
                           env=env, check=True)
        audit = ''.join(f'import {module}\n' for module in MODULES)
        audit += ''.join(f'#print axioms RandomKripke.{name}\n' for name in names)
        result = subprocess.run(['lean', '--stdin'], cwd=ROOT, env=env,
                                input=audit, encoding='utf-8', stdout=subprocess.PIPE)
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        if 'sorryAx' in result.stdout or not names:
            raise RuntimeError("Invalid Lean dependency report")
        reported = re.findall(r"(?m)^'RandomKripke\.([^']+)' (?:depends on axioms:|does not depend on any axioms)", result.stdout)
        if sorted(reported) != sorted(names):
            raise RuntimeError("Incomplete Lean dependency report")
        for group in re.findall(r'depends on axioms: \[([^]]*)\]', result.stdout):
            if set(re.split(r',\s*', group.strip())) - {'Classical.choice', 'propext', 'Quot.sound'}:
                raise RuntimeError(f"Unexpected proof dependency: {group}")
        print(f"Checked {len(names)} Lean declarations in {len(MODULES)} modules.", flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean()
    for script in ('cycle_separator_audit', 'missing_cycle_logic', 'rooted_cycle_audit',
                   'fair_neighbours_audit', 'rectangle_transfer_audit',
                   'transfer_window_audit', 'transfer_gap_certificate'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (script+'.py'))],
                       cwd=ROOT, check=True)
