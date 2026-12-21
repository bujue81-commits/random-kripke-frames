import RandomKripke.PrunedThree

/-! The nine-row reduction of four representatives is exactly a pair of
nonempty, possibly overlapping sets with cross absences and full exterior hits.
The remaining probability estimate for overlapping sets is a hand proof. -/
namespace RandomKripke
open ProfileRules

def crossPair {X : Type} (R : X → X → Prop) (A B : X → Prop) :=
  (∃ x, A x) ∧ (∃ x, B x) ∧
  (∀ x, A x → ¬ reaches R B x) ∧ (∀ x, B x → ¬ reaches R A x) ∧
  ∀ x, ¬ A x → ¬ B x → reaches R A x ∧ reaches R B x

abbrev crossRule := ruleBits 0x1010108010503000

def crossFacts (M H : Mask 3) :=
  H 2 ∧ (M 0 → ¬ H 1) ∧ (M 1 → ¬ H 0) ∧
    (¬ M 0 → ¬ M 1 → H 0 ∧ H 1) ∧
    (M 2 → M 0 ∨ M 1 → ¬ H 0 ∧ ¬ H 1)

set_option maxHeartbeats 3000000 in
theorem cross_facts {M H : Mask 3} (row : crossRule M H) : crossFacts M H := by
  have check : ∀ u v : Fin 8, Nat.testBit 0x1010108010503000 (8*u.val+v.val) = true →
      crossFacts (digitBit u) (digitBit v) := by
    simp only [crossFacts]
    decide
  obtain ⟨u,v,a,b,c⟩ := row
  rw [funext (fun i => propext (a i)),funext (fun i => propext (b i))]
  exact check u v c

variable {n : Nat} {R : Fin n → Fin n → Prop} {P : Fin 3 → Fin n → Prop}

theorem cross_necessary (x : Fin n) (sat : satisfies crossRule R P) :
    crossPair R (P 0) (P 1) := by
  have facts : satisfies crossFacts R P := fun v => cross_facts (sat v)
  have ext : ∃ z, ¬ P 0 z ∧ ¬ P 1 z := by
    obtain ⟨y,_,py⟩ := (facts x).1
    by_cases h : P 0 y ∨ P 1 y
    · obtain ⟨ma,mb⟩ := (facts y).2.2.2.2 py h
      obtain ⟨z,e,_⟩ := (facts y).1
      exact ⟨z,fun p => ma ⟨z,e,p⟩,fun p => mb ⟨z,e,p⟩⟩
    exact ⟨y,not_or.mp h⟩
  obtain ⟨z,a,b⟩ := ext
  obtain ⟨⟨u,_,pu⟩,⟨v,_,pv⟩⟩ := (facts z).2.2.2.1 a b
  exact ⟨⟨u,pu⟩,⟨v,pv⟩,fun t => (facts t).2.1,fun t => (facts t).2.2.1,
    fun t => (facts t).2.2.2.1⟩

theorem cross_row {M H : Mask 3} (c : M 2 ↔ ¬ M 0 ∧ ¬ M 1) (hit : H 2)
    (a : M 0 → ¬ H 1) (b : M 1 → ¬ H 0) (both : ¬ M 0 → ¬ M 1 → H 0 ∧ H 1) :
    crossRule M H := by
  have make (u v : Fin 8) (ok : Nat.testBit 0x1010108010503000 (8*u.val+v.val) = true)
      (p : (M 0 ↔ digitBit u 0) ∧ (M 1 ↔ digitBit u 1) ∧ (M 2 ↔ digitBit u 2))
      (q : (H 0 ↔ digitBit v 0) ∧ (H 1 ↔ digitBit v 1) ∧ (H 2 ↔ digitBit v 2)) :
      crossRule M H := by
    refine ⟨u,v,?_,?_,ok⟩
    · intro i
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl
      exact p.1
      exact p.2.1
      exact p.2.2
    intro i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    exact q.1
    exact q.2.1
    exact q.2.2
  by_cases ma : M 0
  · have hb := a ma
    by_cases mb : M 1
    · have ha := b mb
      apply make 3 4 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide
    by_cases ha : H 0
    · apply make 1 5 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide
    apply make 1 4 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide
  by_cases mb : M 1
  · have ha := b mb
    by_cases hb : H 1
    · apply make 2 6 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide
    apply make 2 4 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide
  obtain ⟨ha,hb⟩ := both ma mb
  apply make 4 7 (by decide) <;> simp [digitBit,c,ma,mb,ha,hb,hit] <;> decide

theorem cross_iff (reg : logRegular 3 n R) :
    (∃ P, satisfies crossRule R P) ↔ ∃ A B, crossPair R A B := by
  constructor
  · rintro ⟨Q,sat⟩
    obtain ⟨z,_,_⟩ := total_row reg Q
    exact ⟨_,_,cross_necessary z sat⟩
  rintro ⟨A,B,⟨u,au⟩,⟨v,bv⟩,a,b,both⟩
  let Q := fun (i : Fin 3) x => if i = 0 then A x else if i = 1 then B x else ¬ A x ∧ ¬ B x
  refine ⟨Q,?_⟩
  intro x
  apply cross_row (by exact Iff.rfl) _ (a x) (b x) (both x)
  obtain ⟨z,_,e,_⟩ := fan_request reg.2.2.1 reg.2.1 [u,v,x] [] (by simp)
    (by simp; have := reg.1; omega) (fun _ => True)
  exact ⟨z,e x (by simp),fun p => b v bv ⟨z,e v (by simp),p⟩,
    fun p => a u au ⟨z,e u (by simp),p⟩⟩

set_option maxHeartbeats 2000000 in
theorem fair_cross_reduction :
    fairLimit (fun _ R => ∀ r, (r,0x1010108010503000) ∈ eightReductions →
      ((∃ P, satisfies (ruleBits r) R P) ↔ ∃ A B, crossPair R A B)) := by
  apply fairTypical.mono (P := pruneRegular)
    (Q := fun _ R => ∀ r, (r,0x1010108010503000) ∈ eightReductions →
      ((∃ P, satisfies (ruleBits r) R P) ↔ ∃ A B, crossPair R A B)) fair_prune_regular
  intro n R reg r member
  have check : prunesTo r 0x1010108010503000 = true :=
    List.all_eq_true.mp eight_reductions_check (r,0x1010108010503000) member
  exact Iff.trans (exists_congr (fun _ => prune_iff reg check)) (cross_iff reg.1)

end RandomKripke
