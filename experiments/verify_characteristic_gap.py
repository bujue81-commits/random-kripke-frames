"""Rebuild and audit the proof concerning Goranko's Conjecture 4.5."""
from pathlib import Path
import subprocess
import sys

from verify_missing_edges import ROOT, check_lean


def dependencies(entry):
    ordered = []

    def visit(name):
        if name in ordered:
            return
        path = ROOT / Path(*name.split('.')).with_suffix('.lean')
        for line in path.read_text(encoding='utf-8').splitlines():
            if line.startswith('import RandomKripke.'):
                visit(line.split()[1])
        ordered.append(name)

    visit(entry)
    return ordered


MODULES = dependencies("RandomKripke.CharacteristicGap")
if "RandomKripke.ForkImages" in dependencies("RandomKripke.FiniteProposal"):
    raise RuntimeError("The finite proof must not import the countable counterframe.")

CLAIMS = """
open RandomKripke
example (u : Bool) {X : Type} {R : X → X → Prop}
    (h : u = false → twoSteps R) {m : Nat} (S : Fin m → Fin m → Prop) (hm : 0 < m) :
    ¬ valid R (characteristic u S) ↔ ∃ f, mapsOnto R S f :=
  characteristic_iff u h S hm
example (u : Bool) :
    ∃ a, usesOnlyZero u a ∧ fairLimit (fun _ R => valid R a) ∧
      ¬ DerivesIn u (fun b => valid bitFrame b ∨
        (fairLimit (fun _ R => valid R b) ∧
          ∃ (n : Nat) (S : Fin n → Fin n → Prop), hasCentre S ∧ b = characteristic u S)) a :=
  conjecture_45_counterexample u
example (u : Bool) (B : Nat → Nat → Prop) (ext : realizesExtensions B) :
    usesOnlyZero u (forkFormula u) ∧ fairLimit (fun _ R => valid R (forkFormula u)) ∧
    (∀ b, valid B b ∨ proposedExtras u b → valid forkEdge b) ∧
    ¬ valid forkEdge (forkFormula u) ∧
    ¬ Derives (fun b => valid B b ∨ proposedExtras u b) (forkFormula u) :=
  characteristic_gap ext u
example (u : Bool) {n : Nat} (S : Fin n → Fin n → Prop) (hc : hasCentre S)
    (h : ∀ b, proposedExtras u b → valid S b) {a : Formula} (ha : fairFormula a) :
    valid S a := finite_central_consequence u hc h ha
example (u : Bool) (B : Nat → Nat → Prop) (ext : realizesExtensions B) :
    usesOnlyZero u (forkFormula u) ∧ fairFormula (forkFormula u) ∧
    ¬ DerivesIn u (fun b => valid B b ∨ ∃ (m : Nat) (S : Fin m → Fin m → Prop),
      hasCentre S ∧ fairFormula (characteristic true S) ∧ b = characteristic u S)
        (forkFormula u) := translated_proposal_gap ext u
example (u : Bool) (B : Nat → Nat → Prop) (ext : realizesExtensions B) :
    ¬ Derives (fun b => valid B b ∨ (fairFormula b ∧ ∃ d, boundedFiniteFailure b d))
      (forkFormula u) := bounded_finite_gap ext u
example (u : Bool) (B : Nat → Nat → Prop) (ext : realizesExtensions B)
    {n : Nat} (R : Fin n → Fin n → Prop) :
    (∀ b, DerivesIn u (fun c => valid B c ∨ proposedExtras u c) b → valid R b) ↔
    (∀ b, inFragment u b ∧ fairFormula b → valid R b) := proposal_finite_frames ext u R
example (u : Bool) :
    ¬ (∀ a, inFragment u a → ¬ proposalLogic bitFrame u a →
      ∃ (m : Nat) (R : Fin m → Fin m → Prop),
        (∀ b, proposalLogic bitFrame u b → valid R b) ∧ ¬ valid R a) :=
  proposal_no_fmp bit_frame_extensions u
example (u : Bool) :
    ¬ finiteFrameProperty u (DerivesIn u (fun b => valid bitFrame b ∨
      (fairFormula b ∧ ∃ d, boundedFiniteFailure b d))) :=
  bounded_no_fmp bit_frame_extensions u
example (u : Bool) :
    (∀ n (R : Fin n → Fin n → Prop), validatesTheory R (proposalLogic bitFrame u) →
      valid R (forkFormula u)) ∧
    (∀ Γ : List Formula, (∀ a ∈ Γ, proposalLogic bitFrame u a) →
      ∃ (m : Nat) (S : Fin m → Fin m → Prop), hasCentre S ∧
        (∀ a, valid bitFrame a ∨ a ∈ Γ → valid S a) ∧ ¬ valid S (forkFormula u)) :=
  proposal_noncompact bit_frame_extensions u
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / 'experiments' / 'fork_frame_audit.py')],
                   cwd=ROOT, check=True)
