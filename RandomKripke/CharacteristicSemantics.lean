import RandomKripke.ForkFormula

/-! Characteristic formulas and their semantics in the two languages. -/

namespace RandomKripke
open Formula

variable {m : Nat}

def labelOf (i : Fin m) := atom i.val

def occursAtSomePoint (u : Bool) (a : Formula) :=
  neg (everywhere u (neg a))

def partitionAt (m : Nat) :=
  conj (neg (allIndices (fun i : Fin m => neg (labelOf i))))
    (allIndices fun i : Fin m => allIndices fun j : Fin m =>
      if i = j then neg (conj (labelOf i) (neg (labelOf i)))
      else neg (conj (labelOf i) (labelOf j)))

open Classical in
noncomputable def edgeAt (S : Fin m → Fin m → Prop) (i j : Fin m) :=
  neg (conj (labelOf i) (neg (if S i j then dia (labelOf j) else neg (dia (labelOf j)))))

noncomputable def diagram (u : Bool) (S : Fin m → Fin m → Prop) :=
  conj (allIndices (fun i : Fin m => occursAtSomePoint u (labelOf i)))
    (conj (partitionAt m) (allIndices fun i => allIndices fun j => edgeAt S i j))

noncomputable def characteristic (u : Bool) (S : Fin m → Fin m → Prop) :=
  neg (everywhere u (diagram u S))

section Semantics

variable {X : Type} (R : X → X → Prop) (V : Nat → X → Prop) (x : X)

theorem occurs_iff (u : Bool) (ht : u = false → twoSteps R) (a : Formula) :
    holds R V (occursAtSomePoint u a) x ↔ ∃ y, holds R V a y := by
  rw [occursAtSomePoint,holds,everywhere_iff _ _ _ _ ht]
  simp [holds]

theorem partition_iff (m : Nat) :
    holds R V (partitionAt m) x ↔
      (∃ i : Fin m, V i.val x) ∧
      (∀ i j : Fin m, V i.val x → V j.val x → i = j) := by
  simp only [partitionAt,holds,all_indices_iff,labelOf]
  constructor
  · rintro ⟨one,dis⟩
    refine ⟨Classical.not_forall.mp one |>.imp (fun _ => Classical.not_not.mp),?_⟩
    intro i j hi hj
    by_cases h : i = j
    · exact h
    · have hh := dis i j
      simp only [h,ite_false,holds] at hh
      exact False.elim (hh ⟨hi,hj⟩)
  · rintro ⟨⟨i,hi⟩,uniq⟩
    refine ⟨fun h => h i hi,?_⟩
    intro j k
    split
    · exact fun h => h.2 h.1
    · rename_i ne
      exact fun h => ne (uniq j k h.1 h.2)

theorem edge_at_iff (S : Fin m → Fin m → Prop) (i j : Fin m) :
    holds R V (edgeAt S i j) x ↔
    (V i.val x → (S i j ↔ ∃ y, R x y ∧ V j.val y)) := by
  by_cases h : S i j <;> simp [edgeAt,labelOf,holds,h]

theorem diagram_iff (u : Bool) (ht : u = false → twoSteps R) (S : Fin m → Fin m → Prop) :
    holds R V (diagram u S) x ↔
      (∀ i : Fin m, ∃ y, V i.val y) ∧
      ((∃ i : Fin m, V i.val x) ∧
        (∀ i j : Fin m, V i.val x → V j.val x → i = j)) ∧
      (∀ i j : Fin m, V i.val x → (S i j ↔ ∃ y, R x y ∧ V j.val y)) := by
  simp only [diagram,holds,all_indices_iff,partition_iff,edge_at_iff,occurs_iff _ _ _ u ht]
  rfl

end Semantics

theorem characteristic_iff {X : Type} {R : X → X → Prop} (u : Bool)
    (ht : u = false → twoSteps R) (S : Fin m → Fin m → Prop) (hm : 0 < m) :
    ¬ valid R (characteristic u S) ↔ ∃ f, mapsOnto R S f := by
  constructor
  · intro bad
    obtain ⟨V,hV⟩ := Classical.not_forall.mp bad
    obtain ⟨x,hx⟩ := Classical.not_forall.mp hV
    have all := (everywhere_iff R V x u ht (diagram u S)).mp (Classical.not_not.mp hx)
    have h (y : X) := (diagram_iff R V y u ht S).mp (all y)
    let f (y : X) := Classical.choose (h y).2.1.1
    have labels (y : X) (i : Fin m) : V i.val y ↔ f y = i := by
      have hy : V (f y).val y := Classical.choose_spec (h y).2.1.1
      exact ⟨fun hi => (h y).2.1.2 _ _ hy hi,fun he => he ▸ hy⟩
    refine ⟨f,?_,?_⟩
    · intro i
      obtain ⟨y,hy⟩ := (h x).1 i
      exact ⟨y,(labels y i).mp hy⟩
    · intro y j
      rw [(h y).2.2 (f y) j ((labels y _).mpr rfl)]
      exact exists_congr (fun z => and_congr Iff.rfl (labels z j))
  · rintro ⟨f,hf⟩ hv
    let V (i : Nat) (y : X) := (f y).val = i
    have eq (i : Fin m) (y : X) : V i.val y ↔ f y = i := ⟨Fin.ext,fun he => congrArg Fin.val he⟩
    obtain ⟨x,_⟩ := hf.1 ⟨0,hm⟩
    apply hv V x
    apply (everywhere_iff _ _ _ _ ht _).mpr
    intro y
    apply (diagram_iff _ _ _ _ ht _).mpr
    refine ⟨?_,⟨⟨f y,rfl⟩,?_⟩,?_⟩
    · intro i
      obtain ⟨z,hz⟩ := hf.1 i
      exact ⟨z,(eq i z).mpr hz⟩
    · exact fun i j hi hj => ((eq i y).mp hi).symm.trans ((eq j y).mp hj)
    · intro i j hi
      rw [← (eq i y).mp hi,hf.2]
      exact exists_congr (fun z => and_congr Iff.rfl (eq j z).symm)

theorem centre_two_steps {X : Type} {R : X → X → Prop} (hc : hasCentre R) : twoSteps R := by
  obtain ⟨c,h⟩ := hc
  exact fun x y => ⟨c,(h x).1,(h y).2⟩

theorem characteristic_self (u : Bool) {S : Fin m → Fin m → Prop} (hc : hasCentre S) :
    ¬ valid S (characteristic u S) := by
  have hm : 0 < m := by obtain ⟨c,_⟩ := hc; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  apply (characteristic_iff u (fun _ => centre_two_steps hc) S hm).mpr
  refine ⟨id,fun z => ⟨z,rfl⟩,?_⟩
  intro x y
  simp

def proposedExtras (u : Bool) (a : Formula) :=
  fairFormula a ∧ ∃ (n : Nat) (S : Fin n → Fin n → Prop), hasCentre S ∧ a = characteristic u S

/-- On finite centred frames the additional axioms alone suffice for
semantic consequence. This contrasts with the countable countermodel. -/
theorem finite_central_consequence (u : Bool) {S : Fin m → Fin m → Prop}
    (hc : hasCentre S) (h : ∀ b, proposedExtras u b → valid S b)
    {a : Formula} (ha : fairFormula a) : valid S a := by
  apply Classical.byContradiction
  intro bad
  apply characteristic_self u hc
  apply h
  refine ⟨?_,m,S,hc,rfl⟩
  have hm : 0 < m := by obtain ⟨c,_⟩ := hc; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  apply fairTypical.mono
    (P := fun _ R => twoSteps R ∧ valid R a)
    (Q := fun _ R => valid R (characteristic u S))
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => valid R a) fair_two_steps ha)
  intro n R hh
  apply Classical.byContradiction
  intro he
  obtain ⟨f,hf⟩ := (characteristic_iff u (fun _ => hh.1) S hm).mp he
  exact bad (image_valid hf hh.2)

end RandomKripke
