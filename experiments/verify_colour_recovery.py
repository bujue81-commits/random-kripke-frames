"""Verify deterministic recovery consequences, the earlier proofs and finite checks."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_row_reduction import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.GuardedSystems")
CLAIMS = EARLIER + """
example {n : Nat} (D : Fin n → Fin n → Prop) :
    constantColours D n ↔ ∃ k, ∀ x y, mergeAt D k x y :=
  constant_iff_merged D
example {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {f : X → Y} (onto : mapsOnto R D f) {m : Nat} (h : constantColours R m) :
    constantColours D m := constant_on_image onto h
example (limit : ∀ m, fairLimit (fun _ R => constantColours R m)) {n : Nat}
    {D : Fin n → Fin n → Prop} (pos : positiveImage D) : fullyMerged D :=
  positive_must_merge limit pos
example {g : Formula} (mat : gateMatrix g) (d : admitsDiagonal g) :
    realisesRule universalOne g ∧ positiveImage universalOne :=
  ⟨diagonal_on_one mat d, universal_one_positive⟩
example (limit : recoveryLimit) {g : Formula} (mat : gateMatrix g) (det : determinedRule g) :
    fairFormula (forbidRule g) ↔ ¬ ∃ M, ruleRow M M g :=
  determined_forbid_iff limit mat det
example (limit : recoveryLimit) (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g, gateMatrix g → ¬ admitsDiagonal g → ¬ determinedRule g →
        ¬ fairLimit (fun _ R => ¬ realisesRule R g) →
        ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ realisesRule D g :=
  fmp_iff_branching_rules limit u
example {l : List Nat} {F : Nat → Formula} {a : Formula}
    (limit : recoveryLimit) (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l) :
    fairFormula (guardQuery l F a) ↔ valid universalOne (guardQuery l F a) :=
  guarded_query_iff limit closed letters
example {l : List Nat} {F : Nat → Formula} {a b : Formula}
    (limit : recoveryLimit) (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l)
    (shape : b = guardQuery l F a ∨ b = localize (guardQuery l F a))
    (outside : ¬ fairFormula b) :
    validatesTheory universalOne fairFormula ∧ ¬ valid universalOne b :=
  guarded_counter_one limit closed letters shape outside
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
