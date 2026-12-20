"""Check the logarithmic threshold, profile equivalence and sharp example."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.Formula
variable {a : Formula} {d : Nat} {T : Fin d → Formula}
example (d : Nat) : fairLimit (logRegular d) := fair_log_regular d
example (ops : operandsOf T a) :
    (¬ fairLimit (fun n R => ¬ lightFailure T a n R)) ↔
    ∃ (m : Nat) (S : Fin m → Fin m → Prop),
      m ≤ 2^(parts a).length ∧ ¬ valid (profileFrame S) a := light_failure_iff ops
example (ops : operandsOf T a) :
    fairLimit (fun n R => ¬ lightFailure T a n R) ∨
      (profileRefutes a ∧ fairLimit (lightFailure T a) ∧
        fairLimit (stableFailure a (profileBound a))) := light_zero_one ops
example (ops : operandsOf T a)
    (recurs : ¬ fairLimit (fun n R => ¬ lightFailure T a n R)) :
    ∃ k, k ≤ profileBound a ∧ ∃ S : Fin k → Fin k → Prop,
      validatesTheory S fairFormula ∧ ¬ valid S a ∧
        fairLimit (fun _ R => ∃ f, mapsOnto R S f) :=
  compact_counterframe (profile_of_recurrent_light ops recurs)
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, ¬ fairFormula a →
        (∀ d (T : Fin d → Formula), operandsOf T a →
          fairLimit (fun n G => ¬ lightFailure T a n G)) →
        ∃ j, ¬ fairLimit (fun n G => ¬ stableFailure a j n G) :=
  fmp_iff_log_mass u
open RandomKripke.ProfileRules
example (g : Rule d) :
    (¬ fairLimit (fun n R => ¬ light g n R)) ↔ accepts g := light_rule_iff g
example (g : Rule d) :
    (∃ m, ∃ (D : Fin m → Fin m → Prop), ∃ P, satisfies g (profileFrame D) P) ↔
      accepts g := profile_rule_iff g
example {g : Rule d} (ok : accepts g) :
    ∃ m, m ≤ 4^d ∧ ∃ (D : Fin m → Fin m → Prop), ∃ P, satisfies g (profileFrame D) P :=
  profile_of_accepts ok
example : ¬ fairFormula traceExclusion ∧ validatesTheory markFive fairFormula ∧
    ¬ valid markFive traceExclusion ∧
    ∀ m (G : Fin m → Fin m → Prop), validatesTheory G fairFormula →
      ¬ valid G traceExclusion → 5 ≤ m := trace_exclusion_sharp
example : fairLimit (fun n G => ∀ V z, ¬ holds G V traceExclusion z →
    let u := (pointsOf (fun x => V 0 x ∨ V 1 x)).length
    fanWidth 2 n - 4 < u ∧ u ≤ n.log2+1) := trace_log_band
example (d : Nat) :
    (¬ fairLimit (fun n G => ¬ stableFailure traceExclusion d n G)) ↔ 1 ≤ d :=
  trace_stable_threshold d
example (u v : Bool) {X : Type} {R : X → X → Prop} (step : twoSteps R) (z : X) :
    (∃ P, satisfies (traceRule u v) R P) ↔ ¬ valid R traceExclusion :=
  trace_rule_iff u v step z
example (u v : Bool) :
    ¬ accepts (traceRule u v) ∧ (∃ P, satisfies (traceRule u v) markFive P) ∧
    ∀ m (D : Fin m → Fin m → Prop), positiveImage D →
      (∃ P, satisfies (traceRule u v) D P) → 5 ≤ m := trace_rule_sharp u v
example (k : Nat) (g : Rule d) :
    (¬ fairLimit (fun _ R => ¬ generatedRule k g R)) ↔
      ∃ (C : Mask d) (F : Fin k → Mask d),
        ¬ fairLimit (fun _ R => ¬ ∃ Q, satisfies (inverseRule g C F) R Q) :=
  union_recurrence_iff k g
example (k : Nat) (g : Rule d) (lower : ∀ t : Rule k,
    (¬ fairLimit (fun _ R => ¬ ∃ Q, satisfies t R Q)) → ruleImage t)
    (recurs : ¬ fairLimit (fun _ R => ¬ generatedRule k g R)) : ruleImage g :=
  generated_rule_image lower recurs
example (u v : Bool) :
    fairLimit (fun n R => 0 < n → ¬ generatedRule 2 (traceRule u v) R) :=
  trace_no_two_generators u v
example {n : Nat} {D : Fin n → Fin n → Prop} (u v : Bool) (pos : positiveImage D) :
    ¬ generatedRule 2 (traceRule u v) D := trace_no_two_image u v pos
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.RuleUnions"), claims=CLAIMS)
    for script in ("refinement", "log_operands", "profile_rules"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / (script + ".py"))],
                       cwd=ROOT, check=True)
