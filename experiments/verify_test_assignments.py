"""Rebuild the simultaneous-assignment proof and check the finite constructions."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

MODULES = dependencies("RandomKripke.TestAssignments")
CLAIMS = """
open RandomKripke
variable {m d : Nat} {S : Fin m → Fin m → Prop} {P : Fin d → Fin m → Prop}
example : simultaneous S P ↔ ∃ L, compatible S P L := simultaneous_iff P
example {T : Fin d → Formula} {a : Formula}
    (test : testsIn T a) (V : Nat → Fin m → Prop) (x : Fin m) (bad : ¬ holds S V a x)
    (L : Fin d → Prop) (ok : compatible S (fun j => holds S V (T j)) L) :
    ∃ k, k ≤ m+4^m ∧ ∃ R : Fin k → Fin k → Prop, validatesTheory R fairFormula ∧
      ¬ valid R a ∧ fairLimit (fun _ G => ∃ f, mapsOnto G R f) :=
  compatible_counterframe test V x bad L ok
example (h : independentTests S P) :
    simultaneous S P ↔ ∀ W, ¬ omitted S P W :=
  (independent_assignment h).trans (omitted_iff P)
example (h : independentTests S P) (ne : ∃ x j, P j x)
    (miss : omitted S P (fun _ => False)) : missedCycle S 1 :=
  omitted_empty_kernel h ne miss
example {W Z : Fin m → Prop} (a : omitted S P W) (b : omitted S P Z) (ne : W ≠ Z) :
    ∃ U V, smallOmission S P U ∧ smallOmission S P V ∧ U ≠ V :=
  two_small_omissions a b ne
example {W : Fin m → Prop} (h : omitted S P W) (u : ∀ Z, omitted S P Z → Z = W)
    (x : Fin m) (hx : W x) : ∃ i, P i x ∧ ∀ y, W y → P i y → y = x :=
  omitted_private h u x hx
example {k : Nat} {R : Fin k → Fin k → Prop}
    (pos : ¬ fairLimit (fun _ G => ¬ ∃ f, mapsOnto G R f))
    {T : Fin d → Formula} {a : Formula} (ht : testsIn T a)
    (V : Nat → Fin m → Prop) (x : Fin m) (bad : ¬ holds S V a x)
    (p : Fin k → Fin m) (onto : ∀ y, ∃ z, p z = y)
    (test : ∀ j z, reaches R (fun w => holds S V (T j) (p w)) z ↔
      reaches S (holds S V (T j)) (p z)) :
    (∀ b, fairFormula b → valid R b) ∧ ¬ valid R a :=
  relabel_counterframe pos ht V x bad p onto test
example : testsIn (fun i : Fin 2 => Formula.atom i.val) twoTestExample := two_test_syntax
example {X : Type} (R : X → X → Prop) :
    ¬ valid R twoTestExample ↔ incomingWitness R := two_test_iff R
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / 'experiments' / 'test_assignments_audit.py')],
                   cwd=ROOT, check=True)
