import RandomKripke.CraigDepth

namespace RandomKripke
open scoped Classical

/-- The same side fails on every cover of the profile. The choice of side
depends only on the candidate, even for the language with universal box. -/
theorem uniform_craig :
    fairLimit (fun _ R => valid R (craigArrow craigLeft craigRight) ∧
      ∀ i, lettersIn (sharedLetter craigLeft craigRight) i →
        (if holds craigFrame leftColour i (craigCell (fun _ => True))
         then ¬ valid R (craigArrow i craigRight)
         else ¬ valid R (craigArrow craigLeft i))) := by
  apply fairTypical.meet (P := fun _ R => valid R (craigArrow craigLeft craigRight)) craig_valid
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R craigFrame f) (fair_profile_image craigOld)
  intro n R cover i only
  obtain ⟨f,hf⟩ := cover
  have alphabet : sharedLetter craigLeft craigRight = (fun j => j = 0) :=
    funext fun j => propext ((craig_syntax true).2.2.2.2 j)
  rw [alphabet] at only
  have eq := both_agree left_both right_both only (craigCell (fun _ => True))
    (craigCell (fun _ => False)) (iff_of_true ⟨trivial,trivial⟩ (fun h => h.1))
  split
  · next yes =>
      intro h
      exact right_witness (craig_arrow_iff.mp (image_valid hf h rightColour _) (eq.mp yes))
  · next no =>
      intro h
      exact no (craig_arrow_iff.mp (image_valid hf h leftColour _) left_witness)

end RandomKripke
