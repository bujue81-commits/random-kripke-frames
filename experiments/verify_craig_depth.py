"""Verify the Craig interpolation depth theorems and their finite witnesses."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_phase_separation import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.MultiplicityBridge")
CLAIMS = EARLIER + """
example (u : Bool) : ¬ craigProperty u := no_craig_property u
example : fairFormula (craigArrow craigLeft craigRight) :=
  craig_valid
example : ¬ ∃ i, interpolates craigLeft craigRight i := craig_no_interpolant
example (u : Bool) :
    inFragment u craigLeft ∧ inFragment u craigRight ∧
    localDepth craigLeft = 2 ∧ localDepth craigRight = 2 ∧
    ∀ j, sharedLetter craigLeft craigRight j ↔ j = 0 := craig_syntax u
example {X : Type} (R : X → X → Prop) :
    valid R (craigArrow craigLeft craigRight) ↔ fourBelow R := craig_correspondence R
example {a b : Formula} (ba : inFragment false a) (bb : inFragment false b)
    (da : localDepth a ≤ 2) (db : localDepth b ≤ 2)
    (small : localDepth a ≤ 1 ∨ localDepth b ≤ 1)
    (common : ∃ j, sharedLetter a b j) (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 1 ∧ interpolates a b i :=
  small_side_craig ba bb da db small common h
example {a b : Formula} (ba : inFragment false a)
    (da : localDepth a ≤ 0) (common : ∃ j, sharedLetter a b j)
    (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 0 ∧ interpolates a b i :=
  zero_antecedent_craig ba da common h
example {a b : Formula} (bb : inFragment false b)
    (db : localDepth b ≤ 0) (common : ∃ j, sharedLetter a b j)
    (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 0 ∧ interpolates a b i :=
  zero_consequent_craig bb db common h
example (trace : fairLimit (fun _ R => twoTraceProperty R)) :
    fairFormula (craigArrow twoCopies markConclusion) := mark_valid trace
example (pos : positiveImage markFive) : ¬ ∃ i, interpolates twoCopies markConclusion i :=
  copies_no_interpolant pos
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity', 'pair_capacity', 'joint_hits', 'three_levels',
                 'phase_separation', 'craig_depth'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
