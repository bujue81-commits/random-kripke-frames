import RandomKripke.AlmostSureFMP

/-! One distinct local diamond operand and arbitrarily nested universal
modalities. The sole obstruction to lifting its truth set from a two-step
frame to the profile frame is the kernel equation. -/

namespace RandomKripke
open Formula

variable {m : Nat} {S : Fin m → Fin m → Prop}

def reaches {X : Type} (R : X → X → Prop) (P : X → Prop) (x : X) :=
  ∃ y, R x y ∧ P y

def respectsTest (S : Fin m → Fin m → Prop) (P : Fin m → Prop)
    (p : ProfilePoint m → Fin m) :=
  ∀ x, reaches (profileFrame S) (fun y => P (p y)) x ↔ reaches S P (p x)

/-- A single assignment on all cells suffices for a whole table of tests. -/
theorem lift_tests {d : Nat} {T : Fin d → Formula} (V : Nat → Fin m → Prop)
    (p : ProfilePoint m → Fin m) (old : ∀ i, p (.inl i) = i)
    (test : ∀ i, respectsTest S (holds S V (T i)) p)
    {a : Formula} (ht : testsIn T a) (x : ProfilePoint m) :
    holds (profileFrame S) (fun j y => V j (p y)) a x ↔ holds S V a (p x) := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg _ ih => exact not_congr (ih ht x)
  | conj _ _ ih jh => exact and_congr (ih ht.1 x) (jh ht.2 x)
  | globalBox a ih =>
    constructor
    · intro h i
      have e := (ih ht (.inl i)).mp (h _)
      rwa [old] at e
    exact fun h y => (ih ht y).mpr (h _)
  | dia a ih =>
    obtain ⟨⟨i,eq⟩,ha⟩ := ht
    have e := test i x
    rw [eq] at e
    exact Iff.trans (exists_congr (fun y => and_congr Iff.rfl (ih ha y))) e

/-- All new points see one hidden point labelled by a member b of P
which sees P. The other new points are labelled by d. -/
theorem hit_assignment (P : Fin m → Prop) (b d : Fin m)
    (hb : P b) (hit : reaches S P b) (hd : reaches S P d)
    (safe : P d → ∀ i, reaches S P i) :
    ∃ p, (∀ i, p (.inl i) = i) ∧ respectsTest S P p := by
  classical
  let p : ProfilePoint m → Fin m := Sum.elim id (fun q => if q = hiddenCell b then b else d)
  refine ⟨p,fun _ => rfl,?_⟩
  rintro (i | q)
  · constructor
    · rintro ⟨j,e,h⟩
      cases j with
      | inl j => exact ⟨j,e,h⟩
      | inr q =>
        have ne : q ≠ hiddenCell b := by rintro rfl; exact e
        exact safe (by simpa [p,ne] using h) i
    · rintro ⟨j,e,h⟩
      exact ⟨.inl j,e,h⟩
  · constructor
    · intro _
      change reaches S P (if q = hiddenCell b then b else d)
      split <;> assumption
    · intro _
      exact ⟨.inr (hiddenCell b),True.intro,by simpa [p] using hb⟩

/-- No new point belongs to P. At each cell the outgoing bits decide
whether to copy a point that sees P or a point that misses P. -/
theorem miss_assignment (P : Fin m → Prop) (c : Fin m)
    (hc : ¬ P c) (miss : ¬ reaches S P c)
    (ind : ∀ i, P i → ¬ reaches S P i) (ht : twoSteps S) :
    ∃ p, (∀ i, p (.inl i) = i) ∧ respectsTest S P p := by
  classical
  let sees := fun q : Boundary m => ∃ i, q.2 i ∧ P i
  have ex (q) (h : sees q) : ∃ i, reaches S P i := by
    obtain ⟨j,_,hj⟩ := h
    obtain ⟨i,_,e⟩ := ht c j
    exact ⟨i,j,e,hj⟩
  let g := fun q => if h : sees q then Classical.choose (ex q h) else c
  have spec (q) : ¬ P (g q) ∧ (reaches S P (g q) ↔ sees q) := by
    unfold g
    split
    · rename_i h
      have hh := Classical.choose_spec (ex q h)
      exact ⟨fun hp => ind _ hp hh,iff_of_true hh h⟩
    · rename_i h
      exact ⟨hc,iff_of_false miss h⟩
  let p : ProfilePoint m → Fin m := Sum.elim id g
  refine ⟨p,fun _ => rfl,?_⟩
  intro x
  have eq : reaches (profileFrame S) (fun y => P (p y)) x ↔
      ∃ i, profileFrame S x (.inl i) ∧ P i := by
    constructor
    · rintro ⟨i,e,h⟩
      cases i with
      | inl i => exact ⟨i,e,h⟩
      | inr q => exact False.elim ((spec q).1 h)
    · rintro ⟨i,e,h⟩
      exact ⟨.inl i,e,h⟩
  cases x with
  | inl => exact eq
  | inr q => exact eq.trans (spec q).2.symm

theorem one_test_assignment (P : Fin m → Prop)
    (ht : twoSteps S) (free : ¬ ∀ i, P i ↔ ¬ reaches S P i) :
    ∃ p, (∀ i, p (.inl i) = i) ∧ respectsTest S P p := by
  by_cases paired : ∃ b, P b ∧ reaches S P b
  · obtain ⟨b,hb,hit⟩ := paired
    by_cases all : ∀ i, reaches S P i
    · exact hit_assignment P b b hb hit hit (fun _ => all)
    obtain ⟨i,hi⟩ := Classical.not_forall.mp all
    obtain ⟨d,e,f⟩ := ht i b
    exact hit_assignment P b d hb hit ⟨b,f,hb⟩ (fun h => False.elim (hi ⟨d,e,h⟩))
  have ind (i) (h : P i) : ¬ reaches S P i := fun he => paired ⟨i,h,he⟩
  by_cases empty : ∃ c, ¬ P c ∧ ¬ reaches S P c
  · obtain ⟨c,hc,miss⟩ := empty
    exact miss_assignment P c hc miss ind ht
  apply False.elim
  apply free
  exact fun i => ⟨ind i,fun miss => Classical.byContradiction (fun h => empty ⟨i,h,miss⟩)⟩

theorem one_test_assignment_iff (P : Fin m → Prop) (ht : twoSteps S) :
    (∃ p, (∀ i, p (.inl i) = i) ∧ respectsTest S P p) ↔
      ¬ ∀ i, P i ↔ ¬ reaches S P i := by
  refine ⟨?_,one_test_assignment P ht⟩
  rintro ⟨p,_,test⟩ eq
  have avoid (q) : ¬ P (p (.inr q)) := fun hp => (eq _).mp hp
    ((test _).mp ⟨.inr q,True.intro,hp⟩)
  let q : Boundary m := (fun _ => False,fun _ => False)
  apply avoid q
  apply (eq _).mpr
  intro h
  obtain ⟨y,e,hy⟩ := (test _).mpr h
  cases y with
  | inl => exact e
  | inr => exact avoid _ hy

theorem one_test_profile {T : Fin 1 → Formula} {a : Formula}
    (test : testsIn T a) (ht : twoSteps S) (free : ¬ missedCycle S 1) (bad : ¬ valid S a) :
    ¬ valid (profileFrame S) a := by
  obtain ⟨V,h⟩ := Classical.not_forall.mp bad
  obtain ⟨x,hx⟩ := Classical.not_forall.mp h
  let P := holds S V (T 0)
  have ok : ¬ ∀ i, P i ↔ ¬ reaches S P i := by
    intro eq
    apply free
    refine ⟨fun _ => P,?_,fun i j ne => False.elim (ne (Subsingleton.elim i j)),fun _ => eq⟩
    intro _
    by_cases h : reaches S P x
    · obtain ⟨y,_,hy⟩ := h
      exact ⟨y,hy⟩
    exact ⟨x,(eq x).mpr h⟩
  obtain ⟨p,old,hp⟩ := one_test_assignment P ht ok
  have all (i : Fin 1) : respectsTest S (holds S V (T i)) p := by
    rw [Subsingleton.elim i 0]
    exact hp
  intro hv
  have he := (lift_tests V p old all test (.inl x)).mp (hv _ _)
  rw [old] at he
  exact hx he

/-- In this fragment the two-step and no-kernel assumptions already
characterize almost sure validity on all finite frames. -/
theorem one_test_iff {T : Fin 1 → Formula} {a : Formula} (test : testsIn T a) :
    fairFormula a ↔
      ∀ m (S : Fin m → Fin m → Prop), twoSteps S → ¬ missedCycle S 1 → valid S a := by
  constructor
  · exact fun ha _ S ht free => Classical.byContradiction (fun bad =>
      one_test_profile test ht free bad (profile_valid S ha))
  intro h
  exact fairTypical.mono
    (P := fun _ R => twoSteps R ∧ ¬ missedCycle R 1)
    (Q := fun _ R => valid R a)
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => ¬ missedCycle R 1)
      fair_two_steps (fair_missed_cycle 1 (by decide)))
    (fun m S he => h m S he.1 he.2)

theorem one_test_fmp {T : Fin 1 → Formula} {a : Formula}
    (test : testsIn T a) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (R : Fin k → Fin k → Prop), validatesTheory R fairFormula ∧
      ¬ valid R a ∧ fairLimit (fun _ G => ∃ f, mapsOnto G R f) := by
  have no := fun h => bad ((one_test_iff test).mpr h)
  obtain ⟨m,h⟩ := Classical.not_forall.mp no
  obtain ⟨S,hs⟩ := Classical.not_forall.mp h
  obtain ⟨ht,hf⟩ := Classical.not_imp.mp hs
  obtain ⟨free,fail⟩ := Classical.not_imp.mp hf
  obtain ⟨k,_,h⟩ := index_profile_failure (one_test_profile test ht free fail)
  exact ⟨k,h⟩

theorem one_test_zero_one {T : Fin 1 → Formula} {a : Formula} (test : testsIn T a) :
    fairFormula a ∨ fairLimit (fun _ R => ¬ valid R a) := by
  by_cases ha : fairFormula a
  · exact Or.inl ha
  obtain ⟨_,S,_,fail,freq⟩ := one_test_fmp test ha
  right
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R S f)
    (Q := fun _ R => ¬ valid R a) freq
  rintro _ _ ⟨f,hf⟩ hv
  exact fail (image_valid hf hv)

theorem localized_one_test_fmp {T : Fin 1 → Formula} {a : Formula}
    (test : testsIn T a) (bad : ¬ fairFormula (localize a)) :
    ∃ (k : Nat) (R : Fin k → Fin k → Prop), validatesTheory R fairFormula ∧
      ¬ valid R (localize a) ∧ fairLimit (fun _ G => ∃ f, mapsOnto G R f) := by
  obtain ⟨k,R,sat,fail,freq⟩ := one_test_fmp test (fun h => bad ((fair_localize _).mpr h))
  have pos : positiveImage R := by
    intro zero
    obtain ⟨_,_,h,no⟩ := fairTypical.possible
      (P := fun _ G => (∃ f, mapsOnto G R f) ∧ ¬ ∃ f, mapsOnto G R f)
      (fairTypical.meet (P := fun _ G => ∃ f, mapsOnto G R f)
        (Q := fun _ G => ¬ ∃ f, mapsOnto G R f) freq zero)
    exact no h
  have centre : hasCentre R := Classical.byContradiction (fun h => pos (fair_noncentral_zero R h))
  exact ⟨k,R,sat,fun hv => fail ((localize_valid (centre_two_steps centre) _).mp hv),freq⟩

end RandomKripke
