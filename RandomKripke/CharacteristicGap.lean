import RandomKripke.ForkImages
import RandomKripke.FiniteProposal

/-! A countermodel for the characteristic-formula proposal.
The same frame works for both languages and the full infinite list. -/

namespace RandomKripke
open Formula

variable {m : Nat}

/-- Every counterexample on a two-step universal frame descends to a
finite bounded-morphic image on which the same formula fails. -/
def finiteImageWitness (a : Formula) :=
  ∀ (X : Type) (R : X → X → Prop), twoSteps R → ¬ valid R a →
    ∃ (n : Nat) (S : Fin n → Fin n → Prop) (f : X → Fin n), mapsOnto R S f ∧ ¬ valid S a

theorem characteristic_finite_witness (u : Bool) {S : Fin m → Fin m → Prop}
    (hc : hasCentre S) : finiteImageWitness (characteristic u S) := by
  intro X R ht bad
  have hm : 0 < m := by obtain ⟨c,_⟩ := hc; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  obtain ⟨f,hf⟩ := (characteristic_iff u (fun _ => ht) S hm).mp bad
  exact ⟨m,S,f,hf,characteristic_self u hc⟩

/-- Every formula in the enlarged family holds on the very same frame. -/
theorem fork_validates_family {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (a : Formula) (ha : valid B a ∨ (fairFormula a ∧ finiteImageWitness a)) :
    valid forkEdge a := by
  rcases ha with hb | ⟨hf,hw⟩
  · obtain ⟨f,hf⟩ := fork_base_image ext
    exact image_valid hf hb
  · apply Classical.byContradiction
    intro bad
    obtain ⟨n,S,f,hmap,hbad⟩ := hw _ _ fork_two_steps bad
    exact hbad (fork_image_fair hmap hf)

theorem fork_validates_proposal {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (a : Formula) (ha : valid B a ∨ proposedExtras u a) : valid forkEdge a := by
  apply fork_validates_family ext
  rcases ha with hb | ⟨hf,n,S,hc,rfl⟩
  · exact Or.inl hb
  · exact Or.inr ⟨hf,characteristic_finite_witness u hc⟩

theorem finite_witness_gap {B : Nat → Nat → Prop} (ext : realizesExtensions B) (u : Bool) :
    usesOnlyZero u (forkFormula u) ∧ fairFormula (forkFormula u) ∧
    ¬ Derives (fun b => valid B b ∨ (fairFormula b ∧ finiteImageWitness b)) (forkFormula u) :=
  ⟨fork_one_letter u,fork_almost_sure u,
    fun h => fork_refutes u (sound (fork_validates_family ext) h)⟩

/-- The countable frame validates the entire proposed basis and refutes
one fixed almost-sure validity. Allow even the unrestricted universal rules. -/
theorem characteristic_gap {B : Nat → Nat → Prop} (ext : realizesExtensions B) (u : Bool) :
    usesOnlyZero u (forkFormula u) ∧ fairFormula (forkFormula u) ∧
    (∀ b, valid B b ∨ proposedExtras u b → valid forkEdge b) ∧
    ¬ valid forkEdge (forkFormula u) ∧
    ¬ Derives (fun b => valid B b ∨ proposedExtras u b) (forkFormula u) :=
  ⟨fork_one_letter u,fork_almost_sure u,fork_validates_proposal ext u,fork_refutes u,
    fun h => fork_refutes u (sound (fork_validates_proposal ext u) h)⟩

theorem conjecture_45_counterexample (u : Bool) :
    ∃ a, usesOnlyZero u a ∧ fairLimit (fun _ R => valid R a) ∧
      ¬ DerivesIn u (fun b => valid bitFrame b ∨ proposedExtras u b) a := by
  obtain ⟨hl,hf,_,_,h⟩ := characteristic_gap bit_frame_extensions u
  exact ⟨_,hl,hf,fun hp => h (forget_fragment hp)⟩

theorem fork_has_no_finite_witness (u : Bool) : ¬ finiteImageWitness (forkFormula u) := by
  intro hw
  obtain ⟨n,S,f,hf,hbad⟩ := hw _ _ fork_two_steps (fork_refutes u)
  exact hbad (fork_image_fair hf (fork_almost_sure u))

end RandomKripke
