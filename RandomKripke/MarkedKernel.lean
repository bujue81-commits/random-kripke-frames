import RandomKripke.OneTestFMP

/-! The deterministic part of a finite countermodel for MODAL-KERNEL
as displayed in Goranko (2020), p. 262. The positive image estimate
for the ten and twelve point targets is a separate hand proof. -/

namespace RandomKripke
open Formula

/-- 0 is the marked point, 1 the unmarked independent set, 2 and 3
miss the unmarked set. Each pair 4/5, 6/7, 8/9 hits the unmarked set
and respectively misses neither, the first, or the second of 2 and 3.
The optional last pair 10/11 misses both. -/
def markedTarget (n : Nat) (x y : Fin n) :=
  4 ≤ y.val ∨
  (y.val = 0 ∧ 3 ≤ x.val ∧ x.val%2 = 1) ∨
  (y.val = 1 ∧ 4 ≤ x.val) ∨
  (y.val = 2 ∧ x.val ≠ 0 ∧ x.val < 10 ∧ x.val ≠ 6 ∧ x.val ≠ 7) ∨
  (y.val = 3 ∧ x.val ≠ 0 ∧ x.val < 10 ∧ x.val ≠ 8 ∧ x.val ≠ 9)

variable {n : Nat}

theorem marked_target_centre (hn : 6 ≤ n) : hasCentre (markedTarget n) := by
  refine ⟨⟨5,hn⟩,fun i => ⟨Or.inl (show 4 ≤ 5 by decide),?_⟩⟩
  simp [markedTarget]
  omega

def markedSet := neg (conj (neg (atom 0)) (neg (atom 1)))

def modalKernel (u : Bool) :=
  neg (conj (conj (conj (neg (atom 0)) (atom 1)) (everywhere u (noInternal markedSet)))
    (neg (dia (neg (dia (atom 0))))))

theorem marked_target_refutes (hn : 6 ≤ n) (u : Bool) : ¬ valid (markedTarget n) (modalKernel u) := by
  let v := fun (p : Nat) (x : Fin n) => (p = 0 ∧ x.val = 1) ∨ (p = 1 ∧ x.val = 0)
  have marked (x) : holds (markedTarget n) v markedSet x ↔ x.val = 1 ∨ x.val = 0 := by
    simp [markedSet,holds,v]
    grind
  intro h
  apply h v ⟨0,by omega⟩
  refine ⟨⟨⟨by simp [holds,v],by simp [holds,v]⟩,?_⟩,?_⟩
  · apply (everywhere_iff _ _ _ _ (fun _ => centre_two_steps (marked_target_centre hn)) _).mpr
    intro x
    rintro ⟨hx,y,e,hy⟩
    rw [marked] at hx hy
    unfold markedTarget at e
    omega
  · rintro ⟨y,edge,no⟩
    have large : 4 ≤ y.val := by
      simpa [markedTarget] using edge
    exact no ⟨⟨1,by omega⟩,Or.inr (Or.inr (Or.inl ⟨rfl,large⟩)),Or.inl ⟨rfl,rfl⟩⟩

theorem modal_kernel_finite_witness (hn : 6 ≤ n) (pos : positiveImage (markedTarget n)) (u : Bool) :
    validatesTheory (markedTarget n) fairFormula ∧ ¬ valid (markedTarget n) (modalKernel u) :=
  ⟨(positive_image_iff _ (by omega)).mp pos,marked_target_refutes hn u⟩

def markedWitness {X : Type} (R : X → X → Prop) :=
  ∃ (x : X) (P : X → Prop), ¬ P x ∧ (∃ i, P i) ∧
    (∀ i j, (i = x ∨ P i) → (j = x ∨ P j) → ¬ R i j) ∧
    (∀ y, R x y → reaches R P y)

theorem modal_kernel_iff {X : Type} {R : X → X → Prop} (ht : twoSteps R) (u : Bool) :
    ¬ valid R (modalKernel u) ↔ markedWitness R := by
  constructor
  · intro bad
    obtain ⟨V,h⟩ := Classical.not_forall.mp bad
    obtain ⟨x,hx⟩ := Classical.not_forall.mp h
    change ¬ ¬ holds R V (conj _ _) x at hx
    obtain ⟨⟨⟨np,q⟩,ind⟩,hit⟩ := Classical.not_not.mp hx
    have good (i) (hi : i = x ∨ V 0 i) : holds R V markedSet i := by
      rintro ⟨h₀,h₁⟩
      rcases hi with rfl | hp
      · exact h₁ q
      · exact h₀ hp
    have sees (y) (e : R x y) : reaches R (V 0) y :=
      Classical.byContradiction (fun no => hit ⟨y,e,no⟩)
    refine ⟨x,V 0,np,?_,?_,sees⟩
    · obtain ⟨y,e,_⟩ := ht x x
      obtain ⟨i,_,hp⟩ := sees y e
      exact ⟨i,hp⟩
    intro i j hi hj e
    exact (everywhere_iff _ _ _ u (fun _ => ht) _).mp ind i
      ⟨good i hi,j,e,good j hj⟩
  · rintro ⟨x,P,np,_,ind,hit⟩ hv
    let V := fun (p : Nat) (y : X) => (p = 0 ∧ P y) ∨ (p = 1 ∧ y = x)
    have mark (i) : holds R V markedSet i → i = x ∨ P i := by
      simp [markedSet,holds,V]
      grind
    apply hv V x
    refine ⟨⟨⟨by simp [holds,V,np],by simp [holds,V]⟩,?_⟩,?_⟩
    · apply (everywhere_iff _ _ _ u (fun _ => ht) _).mpr
      intro i
      rintro ⟨hi,j,e,hj⟩
      exact ind i j (mark i hi) (mark j hj) e
    · rintro ⟨y,e,no⟩
      obtain ⟨j,edge,hj⟩ := hit y e
      exact no ⟨j,edge,Or.inl ⟨rfl,hj⟩⟩

end RandomKripke
