"""Rebuild the finite-frame reductions, two fragments and marked targets."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

MODULES = dependencies("RandomKripke.MarkedKernel")
CLAIMS = """
open RandomKripke
example (m : Nat) (T : Fin m → Fin m → Prop) :
    fairLimit (fun _ R => ∃ f, mapsOnto R (profileFrame T) f) :=
  fair_profile_image T
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, ¬ fairFormula a → ∃ (m : Nat) (S : Fin m → Fin m → Prop),
        (¬ fairLimit (fun _ R => ¬ ∃ f, mapsOnto R S f)) ∧ ¬ valid S a :=
  almost_sure_fmp_iff u
example (u : Bool) :
    ¬ finiteFrameProperty u (almostSureLogic u) ↔
      ∃ a, ¬ fairFormula a ∧ ∀ d, fairLimit (fun _ R =>
        ∀ m, m ≤ d → ∀ S : Fin m → Fin m → Prop,
          (∃ f, mapsOnto R S f) → valid S a) := fmp_failure_iff u
example {a : Formula} (frag : inFragment false a) (le : localDepth a ≤ 2)
    (bad : ¬ fairFormula a) :
    ∃ k, k ≤ 2^(parts a).length + 4^(2^(parts a).length) ∧ ∃ S : Fin k → Fin k → Prop,
      (∀ b, fairFormula b → valid S b) ∧ ¬ valid S a ∧
      fairLimit (fun _ R => ∃ f, mapsOnto R S f) :=
  depth_two_fmp frag le (fun h => bad h.2)
example {a : Formula} (h : shallow 2 a) :
    fairFormula a ↔ valid bitFrame a := shallow_base_iff bit_frame_extensions h
example {T : Fin 1 → Formula} {a : Formula} (h : testsIn T a) :
    fairFormula a ↔ ∀ m (S : Fin m → Fin m → Prop),
      twoSteps S → ¬ missedCycle S 1 → valid S a := one_test_iff h
example {T : Fin 1 → Formula} {a : Formula} (h : testsIn T a) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), (∀ b, fairFormula b → valid S b) ∧
      ¬ valid S a ∧ fairLimit (fun _ R => ∃ f, mapsOnto R S f) := one_test_fmp h bad
example {T : Fin 1 → Formula} {a : Formula} (h : testsIn T a)
    (bad : ¬ fairFormula (localize a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (localize a) ∧ fairLimit (fun _ R => ∃ f, mapsOnto R S f) :=
  localized_one_test_fmp h bad
example {n : Nat} (R : Fin n → Fin n → Prop) (h : twoSteps R) (u : Bool) :
    ¬ valid R (modalKernel u) ↔
    ∃ (x : Fin n) (P : Fin n → Prop), ¬ P x ∧ (∃ i, P i) ∧
      (∀ i j, (i = x ∨ P i) → (j = x ∨ P j) → ¬ R i j) ∧
      (∀ y, R x y → ∃ z, R y z ∧ P z) := modal_kernel_iff h u
example (u : Bool) :
    ¬ valid (markedTarget 10) (modalKernel u) ∧ ¬ valid (markedTarget 12) (modalKernel u) :=
  ⟨marked_target_refutes (by decide) u,marked_target_refutes (by decide) u⟩
example :
    finiteFrameProperty false (almostSureLogic false) ↔
    finiteFrameProperty true (almostSureLogic true) := fmp_languages
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / 'experiments' / 'as_fmp_audit.py')],
                   cwd=ROOT, check=True)
