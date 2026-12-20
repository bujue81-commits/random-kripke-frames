import RandomKripke.ShadowEight

/-! The 23-row rule separates unrestricted realization from realization
by a light valuation. Every profile fails it despite the eight-point image. -/
namespace RandomKripke
open ProfileRules

abbrev residualRule := ruleBits 0x081d1b8f00513198

def residualFacts (M H : Mask 3) :=
  ((M 0 → H 0) → (M 1 → H 1) → (M 2 → H 2) →
    (H 2 ∨ (H 0 ∧ H 1)) ∧ (M 0 → ¬ H 1) ∧ (M 2 → H 0 ∧ H 1)) ∧
  (H 2 → ¬ M 0 → ¬ M 1 → (H 0 ↔ H 1)) ∧
  (M 0 → H 1 → M 2 ∧ H 0 ∧ ¬ H 2) ∧
  (M 1 → H 0 → M 2 ∧ H 1 ∧ ¬ H 2) ∧
  (M 0 → M 1 → H 0 ∧ ¬ H 2)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem residual_facts {M H : Mask 3} (row : residualRule M H) : residualFacts M H := by
  have check : ∀ u v : Fin 8, Nat.testBit 0x081d1b8f00513198 (8*u.val+v.val) = true →
      residualFacts (fun i => u.val.testBit i.val = true) (fun i => v.val.testBit i.val = true) := by
    simp only [residualFacts]
    decide
  obtain ⟨u,v,a,b,c⟩ := row
  rw [funext (fun i => propext (a i)),funext (fun i => propext (b i))]
  exact check u v c

theorem residual_no_profile : ¬ accepts residualRule := by
  rintro ⟨U,L,K,closed,_,kl,supply,seed,safe⟩
  have zero : U (fun _ => False) := closed _ (by simp)
  have atL : ∃ M, residualRule M L ∧ sub M K := by
    obtain ⟨M,e,s⟩ := safe _ zero
    exact ⟨M,by simpa using e.2.2.2,s⟩
  obtain ⟨M,r,s⟩ := atL
  have ml (i) (h : M i) := kl i (s i h)
  have sep : L 0 → ¬ L 1 := by
    intro a b
    obtain ⟨N,H,e,z,f,g⟩ := seed 0 a
    have nh (i) (h : N i) := g i (f i h)
    exact ((residual_facts e.2.2.2).1 (nh 0) (nh 1) (nh 2)).2.1 z (g 1 b)
  have c := ((residual_facts r).1 (ml 0) (ml 1) (ml 2)).1.resolve_right
    (fun h => sep h.1 h.2)
  obtain ⟨N,H,e,cn,f,g⟩ := seed 2 c
  have nh (i) (h : N i) := g i (f i h)
  have both := ((residual_facts e.2.2.2).1 (nh 0) (nh 1) (nh 2)).2.2 cn
  have ka : ¬ K 0 := by
    intro k
    obtain ⟨Y,V,ev,y,_⟩ := supply H e.2.1 1 both.2
    have t := (residual_facts ev.2.2.2).2.2.2.1 y (ev.2.2.1 0 k)
    obtain ⟨Z,W,ew,z,zw⟩ := supply V ev.2.1 1 t.2.1
    exact t.2.2 (zw 2 ((residual_facts ew.2.2.2).2.2.2.1 z (ew.2.2.1 0 k)).1)
  have kb : ¬ K 1 := by
    intro k
    obtain ⟨Y,V,ev,y,_⟩ := supply H e.2.1 0 both.1
    have t := (residual_facts ev.2.2.2).2.2.1 y (ev.2.2.1 1 k)
    obtain ⟨Z,W,ew,z,zw⟩ := supply V ev.2.1 0 t.2.1
    exact t.2.2 (zw 2 ((residual_facts ew.2.2.2).2.2.1 z (ew.2.2.1 1 k)).1)
  have eq := (residual_facts r).2.1 c (fun h => ka (s 0 h)) (fun h => kb (s 1 h))
  have lb : ¬ L 1 := fun h => sep (eq.mpr h) h
  have paired (J) (u : U J) (a : J 0) : J 1 := by
    obtain ⟨X,ok,t⟩ := safe J u
    have same := (residual_facts ok.2.2.2).2.1 (Or.inl c)
      (fun h => ka (t 0 h)) (fun h => kb (t 1 h))
    exact (same.mp (Or.inr a)).resolve_left lb
  obtain ⟨Y,V,ev,y,_⟩ := supply H e.2.1 0 both.1
  have t := (residual_facts ev.2.2.2).2.2.2.2 y (paired Y ev.1 y)
  obtain ⟨Z,W,ew,z,zw⟩ := supply V ev.2.1 0 t.1
  have u := (residual_facts ew.2.2.2).2.2.2.2 z (paired Z ew.1 z)
  have k := (residual_facts ew.2.2.2).2.2.2.1 (paired Z ew.1 z) u.1
  exact t.2 (zw 2 k.1)

theorem residual_log_separation :
    fairLimit (fun _ R => (∃ P, satisfies residualRule R P) ∧
      ∀ P, satisfies residualRule R P → logMass P) := by
  have zero : fairLimit (fun n R => ¬ light residualRule n R) :=
    Classical.byContradiction (fun recurs => residual_no_profile
      ((light_rule_iff _).mp recurs))
  apply fairTypical.mono (P := fun n R => (∃ P, satisfies residualRule R P) ∧ ¬ light residualRule n R)
    (Q := fun _ R => (∃ P, satisfies residualRule R P) ∧ ∀ P, satisfies residualRule R P → logMass P)
    (fairTypical.meet (P := fun _ R => ∃ P, satisfies residualRule R P)
      (Q := fun n R => ¬ light residualRule n R) residual_23.2 zero)
  exact fun _ _ h => ⟨h.1,fun P sat => Classical.byContradiction (fun no => h.2 ⟨P,sat,no⟩)⟩

end RandomKripke
