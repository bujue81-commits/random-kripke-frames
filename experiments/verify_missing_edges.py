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
    'RandomKripke.MissedBinomial',
    'RandomKripke.CycleEnvelope',
    'RandomKripke.MissedColumns',
    'RandomKripke.CycleUnion',
    'RandomKripke.MissedCycleLimit',
    'RandomKripke.MissedCycleLogics',
    'RandomKripke.RepairMoments',
    'RandomKripke.RepairOverlap',
    'RandomKripke.RepairSelections',
    'RandomKripke.RepairEdges',
    'RandomKripke.RepairCompletion',
    'RandomKripke.FairSeparation',
    'RandomKripke.TestHierarchy',
    'RandomKripke.CycleExtensions',
]


CHECKS = (
    'cycle_separator_audit', 'missing_cycle_logic', 'rooted_cycle_audit',
    'fair_neighbours_audit', 'rectangle_transfer_audit', 'transfer_window_audit',
    'transfer_gap_certificate', 'cycle_estimate_audit', 'cycle_extension_audit',
)

# Check the public theorem types separately from their proofs.
CLAIMS = """
open RandomKripke
example (u : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero u (cycleSeparator u m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator u m)) ∧
      ¬ Derives (fun b => valid bitFrame b ∨ b ∈ Γ) (cycleSeparator u m) :=
  explicit_fair_separation u Γ hs
example : ¬ finiteNormalBasis bitFrame false := no_finite_normal_basis false
example : ¬ finiteNormalBasis bitFrame true := no_finite_normal_basis true
example (d m : Nat) (hm : 1 ≤ m) :
    testLogic bitFrame d (cycleSeparator true m) ↔ m ≤ d :=
  universal_test_threshold bit_frame_extensions d m hm
example (a : Formula) :
    (∃ d, testLogic bitFrame d a) ↔ fairLimit (fun _ R => valid R a) :=
  test_logic_union bit_frame_extensions a
example (u : Bool) :
    ¬ ∃ Γ : List Formula, (∀ b ∈ Γ, inFragment u b) ∧
      ∀ b, DerivesIn u (fun c => valid bitFrame c ∨ c ∈ Γ) b ↔
        inFragment u b ∧ fairLimit (fun _ R => valid R b) :=
  no_bit_frame_basis_in u
example (u : Bool) (S T : Nat → Prop) :
    finiteCover u (cycleTheory bitFrame u T) (cycleTheory bitFrame u S) ↔
    ∃ N, ∀ i ≥ N, S i → T i :=
  finite_cover_iff bit_frame_extensions u S T
example (S T : Nat → Prop) (d : Nat) :
    coversWith true (cycleTheory bitFrame true T) (cycleTheory bitFrame true S)
      (testHelp true d) ↔ ∀ i ≥ d, S i → T i :=
  universal_cover_iff bit_frame_extensions d S T
example (S T : Nat → Prop) (d : Nat) :
    (∃ b, usesOnlyZero true b ∧ cycleTheory bitFrame true S b ∧
      testsIn (fun j : Fin d => backName j.val) b ∧
      coversWith true (cycleTheory bitFrame true T) (cycleTheory bitFrame true S)
        (fun c => c = b)) ↔ ∀ i ≥ d, S i → T i :=
  optimal_supplement_iff bit_frame_extensions d S T
"""


def check_lean(replay=False, modules=MODULES, claims=CLAIMS):
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        names = []
        for module in modules:
            path = Path(*module.split('.')).with_suffix('.lean')
            src = (ROOT / path).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|admit|sorryAx|axiom)\b', src):
                raise ValueError(f"Unexpected token in {path}")
            names.extend(re.findall(r"(?m)^theorem\s+([A-Za-z_][A-Za-z_0-9']*)\b", src))
            obj = (Path(tmp) / path).with_suffix('.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(['lean', '-o', str(obj), str(path)], cwd=ROOT,
                           env=env, check=True)
        audit = ''.join(f'import {module}\n' for module in modules)
        audit += claims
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
        groups = re.findall(r'depends on axioms:\s*\[([^]]*)\]', result.stdout)
        if len(groups) != result.stdout.count("depends on axioms:"):
            raise RuntimeError("Unreadable Lean dependency report")
        for group in groups:
            if set(re.split(r',\s*', group.strip())) - {'Classical.choice', 'propext', 'Quot.sound'}:
                raise RuntimeError(f"Unexpected proof dependency: {group}")
        if replay:
            subprocess.run(['leanchecker', '--fresh', modules[-1]],
                           cwd=ROOT, env=env, check=True)
        print(f"Checked {len(names)} Lean declarations in {len(modules)} modules.", flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:])
    for script in CHECKS:
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (script+'.py'))],
                       cwd=ROOT, check=True)
    print(f"Passed {len(CHECKS)} finite checks.", flush=True)
