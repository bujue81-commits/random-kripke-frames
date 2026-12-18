"""Verify the three-level guard, unit rate and finite checks."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_joint_hits import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.ThreeLevels")
CLAIMS = EARLIER + """
example {d : Nat} {A J : Fin d → Prop} (rich : colouredPrinciple (threeLevels A J))
    {T : Fin d → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (levelGuard T A J a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (levelGuard T A J a) ∧ positiveImage S :=
  level_guard_fmp rich test closed bad
example {c q : Nat} (hc : 1 ≤ c) (hq : 1 ≤ q) : unitRate c q ↔ c+q ≤ 4 :=
  unit_rate_iff hc hq
open Formula
example {a b : Formula} (apart : fairFormula (neg (conj a b)))
    (ha : positiveAtZero a) (hb : positiveAtZero b) :
    (¬ fairFormula (neg a)) ∧ (¬ fairFormula (neg b)) ∧
    fairFormula (neg (conj (padZero a) (padZero b))) ∧
    ¬ ∃ i, usesOnlyZero true i ∧
      fairFormula (neg (conj (padZero a) (neg i))) ∧
      fairFormula (neg (conj i (padZero b))) :=
  disjoint_windows apart ha hb
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity', 'pair_capacity', 'joint_hits', 'three_levels'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
