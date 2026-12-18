"""Check the depth-three and finite row equivalences, then audit the two-test lists."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_colour_capacity import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.LocalRuleReduction")
CLAIMS = EARLIER + """
example {X : Type} {R : X → X → Prop} {a : Formula} (basic : inFragment false a) :
    valid R (compileGlobal a) ↔ valid R a := compile_valid basic
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, inFragment false a → localDepth a = 3 → ¬ fairFormula a →
        ∃ (n : Nat) (R : Fin n → Fin n → Prop),
          validatesTheory R (almostSureLogic false) ∧ ¬ valid R a :=
  fmp_iff_depth_three u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g i, gateMatrix g → ¬ fairFormula (matrixTest g i) → basicWitness (matrixTest g i) :=
  fmp_iff_matrix u
example (u : Bool) :
    ¬ finiteFrameProperty u (almostSureLogic u) ↔
      ∃ g i, gateMatrix g ∧ localDepth (matrixTest g i) = 3 ∧
        ¬ fairFormula (matrixTest g i) ∧ ¬ basicWitness (matrixTest g i) :=
  obstruction_depth_three u
example (u e : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ l, fairLimit (imageRows e (rowBits l)) := fmp_iff_row_property u e
example : rowProperty false ↔ rowProperty true := pointed_iff_full_rows
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ d, capacityPrinciple (allTests d) := fmp_iff_all_capacities u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ d, colouredPrinciple (allTests d) := fmp_iff_coloured_principle u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ l, fairLimit (someRows l) :=
  fmp_iff_some_rows u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g, gateMatrix g → ¬ fairLimit (fun _ R => ¬ realisesRule R g) →
        ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ realisesRule D g :=
  fmp_iff_local_rules u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g, gateMatrix g → localDepth (forbidRule g) = 3 →
        ¬ fairFormula (forbidRule g) → basicWitness (forbidRule g) :=
  fmp_iff_forbid_rule u
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
