"""Rebuild the finite six-point witnesses and their conditional consequences."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
open RandomKripke.ProfileRules
example : satisfies (ruleBits 0x2000012000000090) markedSix markedVal :=
  marked_six_realizes marked_six_codes.1
example : satisfies (ruleBits 0x200001a100000090) markedSix markedVal :=
  marked_six_realizes marked_six_codes.2.1
example : satisfies (ruleBits 0x6e0e4fef020a00de) markedSix markedVal :=
  marked_six_realizes marked_six_codes.2.2
example (p : positiveImage markedSix) : ruleImage (ruleBits 0x6e0e4fef020a00de) :=
  marked_six_image marked_six_codes.2.2 p
example (p : fairLimit (fun _ R => ∃ f, mapsOnto R markedSix f)) :
    ruleImage (ruleBits 0x6e0e4fef020a00de) ∧
      fairLimit (fun _ R => ∃ P, satisfies (ruleBits 0x6e0e4fef020a00de) R P) :=
  marked_six_transfer marked_six_codes.2.2 p
example : satisfies (ruleBits 0x0abf0b8f02fb00ba) outerSix (outerVal false) :=
  outer_six_realizes outer_six_codes.1.2.2
example : satisfies (ruleBits 0x0e0fcfaf020a00de) outerSix (outerVal true) :=
  outer_six_realizes outer_six_codes.2.2.2
example (p : positiveImage outerSix) :
    ruleImage (ruleBits 0x0abf0b8f02fb00ba) ∧ ruleImage (ruleBits 0x0e0fcfaf020a00de) :=
  ⟨outer_six_image outer_six_codes.1.2.2 p, outer_six_image outer_six_codes.2.2.2 p⟩
example (p : fairLimit (fun _ R => ∃ f, mapsOnto R outerSix f)) :
    positiveImage outerSix ∧ fairLimit (fun _ R =>
      (∃ P, satisfies (ruleBits 0x0abf0b8f02fb00ba) R P) ∧
      (∃ P, satisfies (ruleBits 0x0e0fcfaf020a00de) R P)) := by
  obtain ⟨pos,lim⟩ := outer_six_transfer p
  exact ⟨pos,fairTypical.mono (P := fun _ R => ∀ b r, outerSupport b r →
    ∃ P, satisfies (ruleBits r) R P) (Q := fun _ R =>
      (∃ P, satisfies (ruleBits 0x0abf0b8f02fb00ba) R P) ∧
      (∃ P, satisfies (ruleBits 0x0e0fcfaf020a00de) R P)) lim
    (fun _ _ h => ⟨h _ _ outer_six_codes.1.2.2,h _ _ outer_six_codes.2.2.2⟩)⟩
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.OuterSix"), claims=CLAIMS)
    subprocess.run([sys.executable, str(ROOT / "experiments" / "six_point_mark.py"), "--check"],
                   cwd=ROOT, check=True)
