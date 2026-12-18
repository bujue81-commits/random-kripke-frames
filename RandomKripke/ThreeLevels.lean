import RandomKripke.ThreePatterns

/-! The logical part of the three-level criterion and the unit-cover
arithmetic. The asymptotic transfer claim remains a separate premise. -/

namespace RandomKripke
open Formula

variable {d : Nat} {X : Type}

def seesMask (R : X → X → Prop) (P : Fin d → X → Prop) (H : Fin d → Prop) (x : X) :=
  ∀ i, reaches R (P i) x ↔ H i

def levelData (R : X → X → Prop) (P : Fin d → X → Prop) (A J : Fin d → Prop) :=
  (∀ i, (∃ x, P i x) ↔ J i) ∧
  (∃ x, seesMask R P (fun _ => False) x) ∧
  (∃ x, seesMask R P A x) ∧
  (∃ x, seesMask R P J x) ∧
  ∀ x, (seesMask R P (fun _ => False) x ∧ (∀ i, A i → ¬ P i x)) ∨
    (seesMask R P A x ∧ (∀ i, ¬ P i x)) ∨ seesMask R P J x

def threeLevels (A J : Fin d → Prop) : Restriction d :=
  fun n R P => 0 < n ∧ levelData R P A J

noncomputable def maskFormula (T : Fin d → Formula) (H : Fin d → Prop) := by
  classical
  exact allIndices fun i => if H i then T i else neg (T i)

def levelOr (a b : Formula) := neg (conj (neg a) (neg b))

noncomputable def levelCondition (T : Fin d → Formula) (A J : Fin d → Prop) := by
  classical
  let seen := maskFormula (fun i => dia (T i))
  let silent := seen (fun _ => False)
  let avoiding := allIndices (fun i => if A i then neg (T i) else neg (conj (T i) (neg (T i))))
  let blank := allIndices (fun i => neg (T i))
  exact conj (maskFormula (fun i => somewhere (T i)) J)
    (conj (somewhere silent)
      (conj (somewhere (seen A))
        (conj (somewhere (seen J))
          (globalBox (levelOr (conj silent avoiding) (levelOr (conj (seen A) blank) (seen J)))))))

noncomputable def levelGuard (T : Fin d → Formula) (A J : Fin d → Prop) (a : Formula) :=
  neg (conj (levelCondition T A J) (neg a))

theorem mask_formula_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (T : Fin d → Formula) (H : Fin d → Prop) :
    holds R V (maskFormula T H) x ↔ ∀ i, holds R V (T i) x ↔ H i := by
  rw [maskFormula,all_indices_iff]
  apply forall_congr'
  intro i
  by_cases h : H i <;> simp [h,holds]

theorem level_or_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X) (a b : Formula) :
    holds R V (levelOr a b) x ↔ holds R V a x ∨ holds R V b x := by
  simp only [levelOr,holds]
  exact ⟨fun no => Classical.byContradiction fun h => no
    ⟨fun ha => h (Or.inl ha),fun hb => h (Or.inr hb)⟩,
    fun h no => h.elim no.1 no.2⟩

theorem level_condition_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (T : Fin d → Formula) (A J : Fin d → Prop) :
    holds R V (levelCondition T A J) x ↔ levelData R (fun i => holds R V (T i)) A J := by
  classical
  have avoid (z : X) (i : Fin d) :
      holds R V (if A i then neg (T i) else neg (conj (T i) (neg (T i)))) z ↔
      (A i → ¬ holds R V (T i) z) := by
    by_cases e : A i <;> simp [e,holds]
  have some_iff (z : X) (b : Formula) : holds R V (somewhere b) z ↔ ∃ y, holds R V b y := by
    simp [somewhere,holds,Classical.not_forall]
  simp only [levelCondition,holds,mask_formula_iff,some_iff,level_or_iff,
    all_indices_iff,avoid,levelData,seesMask,reaches]

theorem mask_formula_tests {T U : Fin d → Formula} (H : Fin d → Prop)
    (h : ∀ i, testsIn T (U i)) : testsIn T (maskFormula U H) := by
  unfold maskFormula
  apply tests_all_indices
  intro i
  split <;> exact h i

theorem level_condition_tests {T : Fin d → Formula} (A J : Fin d → Prop)
    (closed : ∀ i, testsIn T (T i)) : testsIn T (levelCondition T A J) := by
  classical
  have seen (H) := mask_formula_tests (T := T) (U := fun i => dia (T i)) H
    (fun i => ⟨⟨i,rfl⟩,closed i⟩)
  have avoid : testsIn T (allIndices (fun i =>
      if A i then neg (T i) else neg (conj (T i) (neg (T i))))) := by
    apply tests_all_indices
    intro i
    split
    · exact closed _
    exact ⟨closed _,closed _⟩
  have blank := tests_all_indices (T := T) (f := fun i => neg (T i)) (fun i => closed i)
  have all := mask_formula_tests (T := T) (U := fun i => somewhere (T i)) J (fun i => closed i)
  exact ⟨all,seen _,seen A,seen J,⟨seen _,avoid⟩,⟨seen A,blank⟩,seen J⟩

theorem level_guard_fmp {A J : Fin d → Prop} (rich : colouredPrinciple (threeLevels A J))
    {T : Fin d → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (levelGuard T A J a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (levelGuard T A J a) ∧ positiveImage S := by
  refine capacity_on_failures (coloured_capacity rich) (T := T)
    ⟨level_condition_tests A J closed,test⟩ ?_ bad
  intro m S V x no
  have h := Classical.byContradiction no
  exact ⟨Nat.zero_lt_of_lt x.isLt,(level_condition_iff S V x T A J).mp h.1⟩

/-- Cleared comparison when the fractional cover costs one and c,q ≥ 1. -/
def unitRate (c q : Nat) : Prop :=
  let x := 2^c
  let y := 2^q
  ((y-1)*x+y)^2 ≤ 4*x*y^2

private theorem deny_unit {x y a b : Nat} (hy : 0 < y) (gap : b^2*(4*x) < a^2)
    (le : a*y ≤ b*((y-1)*x+y)) : ¬ ((y-1)*x+y)^2 ≤ 4*x*y^2 := by
  intro h
  have lo := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos (n := 2) hy)
  have hi := Nat.pow_le_pow_left le 2
  rw [Nat.mul_pow,Nat.mul_pow] at hi
  rw [Nat.mul_assoc] at lo
  exact Nat.not_le_of_lt lo (Nat.le_trans hi (Nat.mul_le_mul_left _ h))

theorem unit_rate_iff {c q : Nat} (hc : 1 ≤ c) (hq : 1 ≤ q) :
    unitRate c q ↔ c+q ≤ 4 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    unfold unitRate at h
    dsimp only at h
    have hy : 2 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have pos : 0 < 2^q := by omega
    rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with rfl|rfl|rfl|big
    · have : 16 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ q by omega)
      exact deny_unit (x := 2) (a := 23) (b := 8) pos (by decide) (by omega) h
    · have : 8 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ q by omega)
      exact deny_unit (x := 4) (a := 9) (b := 2) pos (by decide) (by omega) h
    · have : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ q by omega)
      exact deny_unit (x := 8) (a := 7) (b := 1) pos (by decide) (by omega) h
    · let x := 2^c
      let y := 2^q
      have hx : 16 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) big
      have p := Nat.mul_le_mul_right x (show y ≤ 2*(y-1) by omega)
      rw [Nat.mul_assoc] at p
      have t : y*x < 2*((y-1)*x+y) := by omega
      have l := Nat.pow_lt_pow_left t (by decide : 2 ≠ 0)
      rw [Nat.mul_pow,Nat.mul_pow] at l
      have u : 2^2*(4*x*y^2) ≤ y^2*x^2 := by
        have a := Nat.mul_le_mul_right (y^2) (Nat.mul_le_mul_right x hx)
        rw [Nat.pow_two x,Nat.mul_comm (y^2)]
        rw [← Nat.mul_assoc,← Nat.mul_assoc]
        exact a
      exact Nat.not_le_of_lt l (Nat.le_trans (Nat.mul_le_mul_left _ h) u)
  · intro h
    have small : ∀ i j : Fin 4, 0 < i.val → 0 < j.val → i.val+j.val ≤ 4 →
        ((2^j.val-1)*2^i.val+2^j.val)^2 ≤ 4*2^i.val*(2^j.val)^2 := by decide
    exact small ⟨c,by omega⟩ ⟨q,by omega⟩ hc hq h

/- If two conditions cannot hold together on typical frames but each
holds on a positive image, a shared dummy letter cannot interpolate. -/

def atFalse : Formula → Prop
  | atom _ => False
  | neg a => ¬ atFalse a
  | conj a b => atFalse a ∧ atFalse b
  | dia a | globalBox a => atFalse a

theorem constant_at_zero {R : X → X → Prop} (serial : ∀ x, ∃ y, R x y)
    {V : Nat → X → Prop} (off : ∀ x, ¬ V 0 x) {a : Formula}
    (only : usesOnlyZero true a) (x : X) : holds R V a x ↔ atFalse a := by
  induction a generalizing x with
  | atom i =>
    change i = 0 at only
    subst i
    exact ⟨off x,False.elim⟩
  | neg a ih => exact not_congr (ih only x)
  | conj a b ia ib => exact and_congr (ia only.1 x) (ib only.2 x)
  | dia a ih =>
    obtain ⟨y,h⟩ := serial x
    exact ⟨fun ⟨z,_,hz⟩ => (ih only z).mp hz,fun t => ⟨y,h,(ih only y).mpr t⟩⟩
  | globalBox a ih =>
    exact ⟨fun h => (ih only.2 x).mp (h x),fun t y => (ih only.2 y).mpr t⟩

def positiveAtZero (a : Formula) :=
  ∃ (k : Nat) (S : Fin k → Fin k → Prop) (V : Nat → Fin k → Prop) (x : Fin k),
    positiveImage S ∧ (∀ y, ¬ V 0 y) ∧ holds S V a x

def padZero (a : Formula) := conj a (neg (conj (atom 0) (neg (atom 0))))

theorem positive_at_zero_not_neg {a : Formula} (ha : positiveAtZero a) :
    ¬ fairFormula (neg a) := by
  obtain ⟨_,S,V,x,pos,_,yes⟩ := ha
  intro h
  exact (positive_image_iff S (Nat.zero_lt_of_lt x.isLt)).mp pos _ h V x yes

theorem positive_bridge {a i : Formula} (ha : positiveAtZero a) (only : usesOnlyZero true i)
    (h : fairFormula (neg (conj (padZero a) (neg i)))) : atFalse i := by
  obtain ⟨_,S,V,x,pos,off,yes⟩ := ha
  have cent : hasCentre S := Classical.byContradiction fun no => pos (fair_noncentral_zero S no)
  obtain ⟨z,hz⟩ := cent
  have ser : ∀ y, ∃ t, S y t := fun y => ⟨z,(hz y).1⟩
  apply (constant_at_zero ser off only x).mp
  apply Classical.byContradiction
  intro no
  exact (positive_image_iff S (Nat.zero_lt_of_lt x.isLt)).mp pos _ h V x
    ⟨⟨yes,fun bad => bad.2 bad.1⟩,no⟩

theorem disjoint_windows {a b : Formula} (apart : fairFormula (neg (conj a b)))
    (ha : positiveAtZero a) (hb : positiveAtZero b) :
    (¬ fairFormula (neg a)) ∧ (¬ fairFormula (neg b)) ∧
    fairFormula (neg (conj (padZero a) (padZero b))) ∧
    ¬ ∃ i, usesOnlyZero true i ∧
      fairFormula (neg (conj (padZero a) (neg i))) ∧
      fairFormula (neg (conj i (padZero b))) := by
  refine ⟨positive_at_zero_not_neg ha,positive_at_zero_not_neg hb,?_,?_⟩
  · apply fairTypical.mono (P := fun _ R => valid R (neg (conj a b)))
      (Q := fun _ R => valid R (neg (conj (padZero a) (padZero b)))) apart
    exact fun _ _ ok V x bad => ok V x ⟨bad.1.1,bad.2.1⟩
  · rintro ⟨i,only,left,right⟩
    have yes := positive_bridge ha only left
    obtain ⟨_,S,V,x,pos,off,h⟩ := hb
    have cent : hasCentre S := Classical.byContradiction fun no => pos (fair_noncentral_zero S no)
    obtain ⟨z,hz⟩ := cent
    have ser : ∀ y, ∃ t, S y t := fun y => ⟨z,(hz y).1⟩
    exact (positive_image_iff S (Nat.zero_lt_of_lt x.isLt)).mp pos _ right V x
      ⟨(constant_at_zero ser off only x).mpr yes,h,fun bad => bad.2 bad.1⟩

end RandomKripke
