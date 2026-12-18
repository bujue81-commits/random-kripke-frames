"""Verify the three-pattern equivalence and the joint-hit draft."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_pair_capacity import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.ThreePatterns")
CLAIMS = EARLIER + """
example {d : Nat} {G : Restriction d} (h : capacityPrinciple G) : colouredPrinciple G :=
  capacity_to_colours h
example : (∀ d, capacityPrinciple (atMostThreePatterns d)) ↔
    colouredPrinciple (exclusiveTests 2) :=
  three_patterns_iff_pair
example {d : Nat} (rich : colouredPrinciple (jointTests d))
    {T : Fin d → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (jointGuard T a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (jointGuard T a) ∧ positiveImage S :=
  joint_guard_fmp rich test closed bad
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity', 'pair_capacity', 'joint_hits'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
