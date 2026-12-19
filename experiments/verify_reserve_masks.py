"""Check the guard, conditional transfer, and sparse-row integer bounds."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.Formula
variable {d n : Nat} {a b : Fin d} {G : Fin n → Fin n → Prop} {U : Fin d → Fin n → Prop}
example (ab : a ≠ b) (cap : markCapacity G) (h : reserveData a b G U) :
    ∀ x y, U b x → U b y → x = y := reserve_unique_mark ab cap h
example (necessary : reserveNecessity a b) (targets : reserveTargets a b)
    (data : reserveData a b G U) (l : Nat) :
    reservePass a b G U ↔ ∃ (k : Nat) (S : Fin k → Fin k → Prop) (T : Fin d → Fin k → Prop),
      positiveImage S ∧ reserveCopies b G U S T l :=
  reserve_support_iff necessary targets data l
example (ab : a ≠ b) (necessary : reserveNecessity a b)
    (targets : reserveTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (reserveGuard a b T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (reserveGuard a b T f) ∧ positiveImage D :=
  reserve_guard_fmp ab necessary targets closed test bad
example (ab : a ≠ b) (necessary : reserveNecessity a b) (targets : reserveTargets a b)
    {T : Fin d → Formula} {f : Formula} (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (reserveGuard a b T f) ↔ reservePresentation a b T f :=
  reserve_failure_iff ab necessary targets closed test
example {h q k t j r m B : Nat} (hq : q = 2^h) (hk : k = q*q)
    (lo : k ≤ t) (hi : t ≤ k+2*q) (small : j ≤ q) (many : 4*q ≤ h*j)
    (block : k*2^k ≤ r*m) (goal : 2*r*B ≤ k*2^(2*q)) :
    (B+1)*(2^(t+1)-subChoices t j)^m ≤ (2^(t+1))^m :=
  reserve_sparse_block hq hk lo hi small many block goal
example {t j h q : Nat} (size : q*q ≤ t+1) (small : h*(j+1) ≤ 5*q) :
    h^2*((t+1)*subChoices t j ^ 2) ≤ 25*subChoices (t+1) (j+1)^2 :=
  reserve_collision_rate size small
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.ReserveDecision"), claims=CLAIMS)
    for name in ("reserve_split", "reserve_masks", "reserve_decision"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / (name+".py"))],
                       cwd=ROOT, check=True)
