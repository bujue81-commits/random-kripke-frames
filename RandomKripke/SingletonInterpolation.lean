import RandomKripke.TwoTraceLimit

/-! An exact criterion for the second half of the asymmetric example.
No image completion or finite model property is required. -/
namespace RandomKripke
open Formula
open scoped Classical

variable {X : Type} {R : X → X → Prop}

/-- Every member of every independent set occurs alone on some row. -/
def allSingletons (R : X → X → Prop) :=
  ∀ S : X → Prop, (∀ x y, S x → S y → ¬ R x y) →
    ∀ x, S x → singletonTrace R S x

noncomputable def pointMap (R : X → X → Prop) (x z : X) : Fin 3 :=
  if z = x then 2 else if R z x then 1 else 0

/-- Both non-mark states are seen from every point, even from x. -/
theorem point_map_onto (ext : extendsUpTo R 2) (x : X) (loop : ¬ R x x) :
    mapsOnto R markThree (pointMap R x) := by
  have fresh (z : X) (b : Prop) : ∃ u, R z u ∧ u ≠ x ∧ (R u x ↔ b) := by
    by_cases e : z = x
    · subst z
      obtain ⟨u,hu,_,h⟩ := ext [x] (by simp) (by simp) (fun _ => True) (fun _ => b) False
      exact ⟨u,(h x (by simp)).1.mpr trivial,by simpa using hu,(h x (by simp)).2⟩
    obtain ⟨u,hu,_,h⟩ := ext [z,x] (by simp [e]) (by simp) (fun _ => True) (fun _ => b) False
    exact ⟨u,(h z (by simp)).1.mpr trivial,fun he => hu (by simp [he]),(h x (by simp)).2⟩
  have zero (z) : ∃ u, R z u ∧ pointMap R x u = 0 := by
    obtain ⟨u,h,e,k⟩ := fresh z False
    exact ⟨u,h,by simp [pointMap,e,k]⟩
  have one (z) : ∃ u, R z u ∧ pointMap R x u = 1 := by
    obtain ⟨u,h,e,k⟩ := fresh z True
    exact ⟨u,h,by simp [pointMap,e,k]⟩
  have two (z) : pointMap R x z = 2 ↔ z = x := by
    unfold pointMap
    by_cases e : z = x
    · simp [e]
    by_cases h : R z x <;> simp [e,h]
  have hit (z) : pointMap R x z = 1 ↔ R z x := by
    by_cases e : z = x
    · simp [pointMap,e,loop]
    by_cases h : R z x <;> simp [pointMap,e,h]
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · intro i
    rcases cases3 i with rfl|rfl|rfl
    · obtain ⟨u,_,h⟩ := zero x; exact ⟨_,h⟩
    · obtain ⟨u,_,h⟩ := one x; exact ⟨_,h⟩
    exact ⟨x,(two x).mpr rfl⟩
  intro z i
  rcases cases3 i with rfl|rfl|rfl
  · exact iff_of_true (Or.inl (by decide)) (zero z)
  · exact iff_of_true (Or.inl (by decide)) (one z)
  simp only [markThree,ne_eq,not_true_eq_false,false_or,two,hit,exists_eq_right]

theorem interpolant_forces_singletons {i : Formula}
    (only : lettersIn (fun j => j = 0) i)
    (left : fairFormula (craigArrow twoCopies i))
    (ext : extendsUpTo R 2) (right : valid R (craigArrow i markConclusion)) :
    allSingletons R := by
  intro S ind x hx
  apply Classical.byContradiction
  intro missing
  let V := fun (j : Nat) (u : X) => if j = 0 then u = x else S u ∧ u ≠ x
  have rule (u) : holds R V markedRule u := by
    constructor
    · apply craig_arrow_iff.mpr
      have active (t) : holds R V (levelOr (atom 0) (atom 2)) t → S t := by
        rw [level_or_iff]
        simp only [holds,V,↓reduceIte,show (2:Nat) ≠ 0 by decide]
        grind
      rintro a ⟨v,e,b⟩
      exact ind u v (active u a) (active v b) e
    apply craig_arrow_iff.mpr
    rintro ⟨t,edge,h⟩
    have tx : t = x := h
    subst t
    apply Classical.byContradiction
    intro no
    apply missing
    refine ⟨u,edge,?_⟩
    intro y hy e
    exact Classical.byContradiction (fun ne => no ⟨y,e,⟨hy,ne⟩,ne⟩)
  have onto := point_map_onto ext x (ind x x hx hx)
  obtain ⟨z,hz⟩ := onto.1 1
  let W := fun (_ : Nat) (j : Fin 3) => j = 2
  have eq : holds R V i z ↔ holds markThree W i 1 := by
    have h := pullback onto W i z
    rw [hz] at h
    refine Iff.trans (agree_on_letters ?_ only z) h
    rintro _ rfl u
    by_cases e : u = x
    · simp [V,W,pointMap,e]
    by_cases a : R u x <;> simp [V,W,pointMap,e,a]
  have yes := craig_arrow_iff.mp (profile_valid craigOld left copyColour _) copies_witness
  have lift : holds markThree W i 1 := by
    have h := pullback mark_eighteen_map W i (testCell True)
    rw [show eighteenMap (testCell True) = 1 by simp [eighteenMap,testCell]] at h
    apply h.mp
    refine (agree_on_letters ?_ only _).mp yes
    rintro _ rfl u
    cases u with
    | inl j => simp [copyColour,W,eighteenMap]
    | inr t =>
      by_cases e : ∃ j, t.2 j <;> simp [copyColour,W,eighteenMap,e]
  apply craig_arrow_iff.mp (right V z) (eq.mpr lift)
  rintro ⟨a,_,bad⟩
  exact bad (fun ⟨b,_,no⟩ => no (rule b))

theorem singleton_interpolation_iff :
    (∃ i, interpolates twoCopies markConclusion i) ↔
      fairLimit (fun _ R => allSingletons R) := by
  constructor
  · rintro ⟨i,only,left,right⟩
    rw [show sharedLetter twoCopies markConclusion = (fun j => j = 0) from
      funext (fun j => propext (mark_syntax.2.2.2.2 j))] at only
    exact fairTypical.mono
      (P := fun _ R => extendsUpTo R 2 ∧ valid R (craigArrow i markConclusion))
      (Q := fun _ R => allSingletons R)
      (fairTypical.meet (P := fun _ R => extendsUpTo R 2)
        (Q := fun _ R => valid R (craigArrow i markConclusion)) (fair_signed_extensions 2) right)
      (fun _ _ h => interpolant_forces_singletons only left h.1 h.2)
  intro all
  refine ⟨dia (atom 0),(mark_syntax.2.2.2.2 0).mpr rfl,?_,?_⟩
  · apply fairTypical.mono (P := fun _ R => twoSteps R)
      (Q := fun _ R => valid R (craigArrow twoCopies (dia (atom 0)))) fair_two_steps
    intro _ _ _ V z
    apply craig_arrow_iff.mpr
    rintro ⟨⟨x,e,h,_⟩,_⟩
    exact ⟨x,e,h⟩
  apply fairTypical.mono (P := fun _ R => twoSteps R ∧ allSingletons R)
    (Q := fun _ R => valid R (craigArrow (dia (atom 0)) markConclusion))
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => allSingletons R)
      fair_two_steps all)
  rintro _ R ⟨step,prop⟩ V z
  apply craig_arrow_iff.mpr
  rintro ⟨x,_,hx⟩ every
  have h := (everywhere_iff R V z false (fun _ => step) markedRule).mp every
  let S := fun t => V 0 t ∨ V 2 t
  have ind : ∀ u v, S u → S v → ¬ R u v := by
    intro u v a b e
    exact craig_arrow_iff.mp (h u).1 ((level_or_iff R V u _ _).mpr a)
      ⟨v,e,(level_or_iff R V v _ _).mpr b⟩
  obtain ⟨u,e,only⟩ := prop S ind x (Or.inl hx)
  obtain ⟨t,r,k,no⟩ := craig_arrow_iff.mp (h u).2 ⟨x,e,hx⟩
  exact no ((only t (Or.inr k) r).symm ▸ hx)

end RandomKripke
