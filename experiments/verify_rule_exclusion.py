"""Replay the relaxed two-cycle bound and the 179 excluded rule codes."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.ProfileRules
example : fairLimit (fun _ R => ¬ ∃ A B, loosePair R A B) := fair_no_loose_pair
example : fairLimit (fun _ R => ∀ r, excludedRule r = true →
    ¬ ∃ P, satisfies (ruleBits r) R P) := fair_all_excluded
example : fairLimit (fun _ R => ¬ ∃ P, satisfies (ruleBits 0x0f1b1d89025b301e) R P) :=
  residual_27
example : fairLimit (fun _ R => ∀ r t, prunesTo r t = true →
    ∀ P, satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P) := fair_prune_iff
example : eightReductions.all (fun p => prunesTo p.1 p.2) = true := eight_reductions_check
example : fairLimit (fun _ R => ∀ r, (r,0x1010108010503000) ∈ eightReductions →
    ((∃ P, satisfies (ruleBits r) R P) ↔ ∃ A B, crossPair R A B)) := fair_cross_reduction
example {n r t : Nat} {R : Fin n → Fin n → Prop} (pos : positiveImage R)
    (member : (r,t) ∈ eightReductions) (P : Fin 3 → Fin n → Prop) :
    satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P := eight_positive_iff pos member
example : excludedThree.length = 179 ∧ excludedThree.Nodup := excluded_three_size
example : excludedThree.all excludedRule = true := excluded_three_check
example : fairLimit (fun _ R => ∀ r ∈ excludedThree, ∀ g : Rule 3,
    (∀ M H, g M H → ruleBits r M H) → ¬ ∃ P, satisfies g R P) := fair_excluded_three
example (r : Nat) (hr : r ∈ excludedThree) : ¬ ruleImage (ruleBits r) :=
  excluded_three_no_image hr
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.ExcludedThree"), claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / "experiments" / "rule_exclusion.py")],
                   cwd=ROOT, check=True)
