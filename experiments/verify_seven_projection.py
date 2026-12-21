"""Check the necessary projection, leaving its probability estimate separate."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.ProfileRules
example : fairLimit (fun _ R => ∀ P, satisfies (ruleBits 0x2faf0e6f04000cbe) R P →
    ∃ v T, sevenProjection R (P 0) v T) := fair_seven_projection
example {n : Nat} {R : Fin n → Fin n → Prop} {P : Fin 3 → Fin n → Prop}
    (reg : logRegular 1 n R) (no : ¬ missedCycle R 1)
    (sat : satisfies (ruleBits 0x0181004100000090) R P) :
    ∃ v T, sevenProjection R (P 0) v T := nested_projection reg no sat
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.SevenProjection"), claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / "experiments" / "seven_projection.py")],
                   cwd=ROOT, check=True)
