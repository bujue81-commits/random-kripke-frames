"""Verify the Craig interpolation depth theorems and their finite witnesses."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_phase_separation import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.MarkFivePositive")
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
example : fairLimit (fun _ R => twoTraceProperty R) := fair_two_trace
example : fairFormula (craigArrow twoCopies markConclusion) := mark_valid_unconditional
example : (∃ i, interpolates twoCopies markConclusion i) ↔
    fairLimit (fun _ R => allSingletons R) := singleton_interpolation_iff
example (n k m : Nat) (h : TraceScale n k m) :
    wordCount n ≤ 16 * fairFailures (fun _ R => allSingletons R) n := trace_recurrence h
example : ¬ fairLimit (fun _ R => allSingletons R) := not_fair_all_singletons
example : ¬ ∃ i, interpolates twoCopies markConclusion i :=
  copies_no_interpolant_unconditional
example : inFragment false twoCopies ∧ inFragment false markConclusion ∧
    localDepth twoCopies = 1 ∧ localDepth markConclusion = 3 ∧
    (∀ i, sharedLetter twoCopies markConclusion i ↔ i = 0) ∧
    fairFormula (craigArrow twoCopies markConclusion) ∧
    ¬ ∃ i, interpolates twoCopies markConclusion i := asymmetric_craig
example (N : Nat) : ∃ n ≥ N, wordCount n ≤ 2048 * eventCount
    (fun w => ∃ f, mapsOnto (fairRows n w) markFive f) := mark_five_recurrence N
example : positiveImage markFive := mark_five_positive
example : validatesTheory markFive fairFormula := mark_five_theory
example : ¬ ∃ i, interpolates twoCopies markConclusion i := copies_via_mark_five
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
                 'phase_separation', 'craig_depth', 'two_trace_weight'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
