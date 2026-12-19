"""Replay the conditional partial-hit theorem and audit finite constructions."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_reserve_masks import CLAIMS as FULL_CLAIMS

CLAIMS = """
open RandomKripke
open RandomKripke.Formula
variable {d n : Nat} {a b : Fin d} {G : Fin n → Fin n → Prop} {P : Fin d → Fin n → Prop}
example (ab : a ≠ b) (cap : markCapacity G) (data : internalData a b G P) :
    ∀ x y, P b x → P b y → x = y := internal_unique_mark ab cap data
example (data : internalData a b G P) (ext : internalExtension a b G P) :
    internalPass a b G P := internal_forced data ext
example (ab : a ≠ b) (necessary : internalNecessity a b)
    (targets : internalTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (internalGuard a b T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (internalGuard a b T f) ∧ positiveImage D :=
  internal_guard_fmp ab necessary targets closed test bad
example (ab : a ≠ b) (necessary : internalNecessity a b)
    (targets : internalTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (internalGuard a b T f) ↔ internalPresentation a b T f :=
  internal_failure_iff ab necessary targets closed test
example {t N a b : Nat} (size : t ≤ N) (ab : a ≤ b)
    (ratio : b*t ≤ a*N) (l : Nat) :
    b^l * (subChoices t l * (2^l-1)^(N-l)) ≤ a^l * (2^l)^N :=
  reserve_kernel_weight size ab ratio l
example {h q k t j u r m B : Nat} (hq : q = 2^h) (hk : k = q*q)
    (pool : u ≤ t) (hi : t ≤ k+2*q) (room : j*q ≤ u) (many : 4*q ≤ h*j)
    (block : k*2^k ≤ r*m) (goal : 2*r*B ≤ k*2^(2*q)) :
    (B+1)*(2^(t+1)-subChoices u j)^m ≤ (2^(t+1))^m :=
  reserve_pool_block hq hk pool hi room many block goal
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.InternalDecision"),
               claims="section\n"+FULL_CLAIMS+"end\n"+CLAIMS)
    for name in ("reserve_masks", "reserve_decision", "reserve_internal", "internal_decision"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / (name+".py"))],
                       cwd=ROOT, check=True)
