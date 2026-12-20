"""Replay the sparse omission theorem, the eight-point image and rule 081d1b8f00513198."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.ProfileRules
example {m : Nat} (E : List (Fin m × Fin m)) (hm : 0 < m) (nd : E.Nodup)
    (density : ∀ f : Fin m → Nat, (∀ i, f i ≤ 1) →
      m * tally E (fun e => f e.1 * f e.2) ≤ (2*m-1) * tally (List.finRange m) f) :
    fairLimit (fun _ R => ∃ f, mapsOnto R (shadowFrame E) f) :=
  fair_shadow E ⟨nd,density⟩ hm
example : mapsOnto (shadowFrame triangleOmissions) triangleEight triangleMap :=
  triangle_quotient
example : fairLimit (fun _ R => ∃ f, mapsOnto R triangleEight f) := fair_triangle_eight
example : validatesTheory triangleEight fairFormula :=
  (positive_image_iff triangleEight (by decide)).mp triangle_eight_positive
example : satisfies (ruleBits 0x081d1b8f00513198) triangleEight triangleVal :=
  triangle_realizes (by unfold triangleSupport; decide)
example : ruleImage (ruleBits 0x0800008000402080) ∧
    fairLimit (fun _ R => ∃ P, satisfies (ruleBits 0x0800008000402080) R P) :=
  triangle_support_image (by unfold triangleSupport; decide)
example : ruleImage (ruleBits 0x081d1b8f00513198) ∧
    fairLimit (fun _ R => ∃ P, satisfies (ruleBits 0x081d1b8f00513198) R P) := residual_23
example : ¬ accepts (ruleBits 0x081d1b8f00513198) := residual_no_profile
example : fairLimit (fun _ R => (∃ P, satisfies residualRule R P) ∧
    ∀ P, satisfies residualRule R P → logMass P) := residual_log_separation
example (code : Nat) (sub : triangleSubrule code) :
    (¬ fairLimit (fun _ R => ¬ ∃ P, satisfies (ruleBits code) R P)) ↔
      triangleSupport code := triangle_minimal code sub
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.ShadowMinimal"), claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / "experiments" / "shadow_rules.py")],
                   cwd=ROOT, check=True)
