"""Verify the shallow disjunction theorem, phase gap and finite audits."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_three_levels import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.PhaseSeparation")
CLAIMS = EARLIER + """
example {a b : Formula} (ba : inFragment false a) (bb : inFragment false b)
    (da : localDepth a ≤ 2) (db : localDepth b ≤ 2)
    (sep : separateLetters a b) (h : fairFormula (levelOr a b)) :
    fairFormula a ∨ fairFormula b := depth_two_hallden ba bb da db sep h
example {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) (ne : a ≠ b) (s t : Nat) :
    let x := a * 2^s
    let y := b * 2^t
    min x y + 2^(min s t) ≤ max x y ∧
      min x y ≤ max a b * 2^(min s t) := odd_phase_gap ha hb ne s t
example {a b : Formula} (za : noZero a) (zb : noZero b)
    (apart : fairFormula (neg (conj a b)))
    (ha : ¬ fairFormula (neg a)) (hb : ¬ fairFormula (neg b)) :
    fairFormula (neg (conj (padZero a) (padZero b))) ∧
    ¬ ∃ i, usesOnlyZero true i ∧
      fairFormula (neg (conj (padZero a) (neg i))) ∧
      fairFormula (neg (conj i (padZero b))) :=
  rare_pair_interpolation za zb apart ha hb
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity', 'pair_capacity', 'joint_hits', 'three_levels',
                 'phase_separation'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
