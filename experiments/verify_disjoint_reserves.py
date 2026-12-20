"""Replay the refinement criteria and the two-reserve and 17-point arguments."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_reserve_internal import CLAIMS as PARTIAL_CLAIMS

CLAIMS = """
open RandomKripke
open RandomKripke.Formula
example (a : Formula) (m : Nat) :
    (∃ k, k ≤ m ∧ ∃ T : Fin k → Fin k → Prop, positiveImage T ∧ ¬ valid T a) ↔
      ¬ fairLimit (fun n R => ¬ refinedFailure a m n R) :=
  bounded_refutation_iff a m
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, ¬ fairFormula a → ∃ d, ¬ fairLimit (fun n R => ¬ stableFailure a d n R) :=
  fmp_stabilization_iff u
example (low : kernelProfileLaw) (high : kernelReadyLaw) (m : Nat) :
    (¬ fairLimit (fun n R => ¬ refinedFailure kernelExclusion m n R)) ↔ 17 ≤ m :=
  kernel_refinement_threshold low high m
example (core : Bool) (l j d z : Nat) (size : j+d = l) :
    (2^j*(2^l-1))^d * innerJoint core (2^l) (2^d) d z ≤
      (2^d)^(l+d+z) * innerSingle core (2^l) d z :=
  inner_joint_near core l j d z size
example (core : Bool) (l j d z : Nat) (size : j+d = l)
    (room : 4*l+2 ≤ 2^l) (gap : 16*l ≤ 2^d) (count : z ≤ 2*l*2^l) :
    (2^l)^(l+d+z) * innerJoint core (2^l) (2^d) d z ≤
      4*(2^j)^j*(2^d)^(l+d+z)*(innerSingle core (2^l) d z)^2 :=
  inner_joint_far core l j d z size room gap count
example (low : kernelProfileLaw) (high : kernelReadyLaw) :
    positiveImage kernel17 ∧ kernelTable kernel17 kernel17Label ∧
    ∀ m (D : Fin m → Fin m → Prop) Q, positiveImage D → kernelTable D Q → 17 ≤ m :=
  kernel17_sharp low high
example : ¬ valid kernel17 kernelExclusion := kernel17_counterexample
example (low : kernelProfileLaw) (high : kernelReadyLaw) :
    ¬ fairFormula kernelExclusion ∧ validatesTheory kernel17 fairFormula ∧
    ¬ valid kernel17 kernelExclusion ∧
    ∀ m (D : Fin m → Fin m → Prop), validatesTheory D fairFormula →
      ¬ valid D kernelExclusion → 17 ≤ m :=
  kernel_formula_sharp low high
example {m : Nat} {D : Fin m → Fin m → Prop} {Q : Fin 4 → Fin m → Prop}
    (all : hasProfiles17 D Q) : 17 ≤ m := kernel17_size all
variable {T : Fin 4 → Formula} {f : Formula}
example (necessary : fourDisjointNecessity) (targets : fourDisjointTargets)
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (fourDisjointGuard T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (fourDisjointGuard T f) ∧ positiveImage D :=
  four_disjoint_guard_fmp necessary targets closed test bad
example (necessary : fourDisjointNecessity) (targets : fourDisjointTargets)
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (fourDisjointGuard T f) ↔ fourDisjointPresentation T f :=
  four_disjoint_failure_iff necessary targets closed test
"""


def replay():
    check_lean(replay=True, modules=dependencies("RandomKripke.DisjointReserves"),
               claims="section\n"+PARTIAL_CLAIMS+"end\n"+CLAIMS)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    replay()
    for name in ("reserve_internal", "refinement", "disjoint_reserves", "disjoint_decision"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / (name+".py"))],
                       cwd=ROOT, check=True)
