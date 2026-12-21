"""Check the unconditional overlap theorem, modal formula and 183 exclusions."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.ProfileRules
example : fairLimit (fun _ R => ¬ ∃ A B, crossPair R A B) := fair_no_cross_pair
example : fairFormula crossExclusion ∧ fairFormula (localize crossExclusion) :=
  fair_cross_formula
example : inFragment false (localize crossExclusion) := localize_basic _
example : excludedWithCross.length = 183 ∧ excludedWithCross.Nodup :=
  excluded_with_cross_size
example : fairLimit (fun _ R => ∀ r ∈ excludedWithCross, ∀ g : Rule 3,
    (∀ M H, g M H → ruleBits r M H) → ¬ ∃ P, satisfies g R P) :=
  fair_excluded_with_cross
example {r : Nat} (mem : r ∈ excludedWithCross) {g : Rule 3}
    (sub : ∀ M H, g M H → ruleBits r M H) : ¬ ruleImage g :=
  excluded_with_cross_no_image mem sub
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.CrossExclusion"), claims=CLAIMS)
    for script in ("rule_exclusion.py", "cross_exclusion.py"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / script)],
                       cwd=ROOT, check=True)
