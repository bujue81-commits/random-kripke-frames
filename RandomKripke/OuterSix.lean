import RandomKripke.MarkedSix

/-! A common quotient for the ten- and seventeen-row tables. Both
valuations can be pulled back along the same bounded morphism. -/
namespace RandomKripke
open ProfileRules

-- x, A, E, T, R₀, R₁. The mark x lies outside the independent set A.
def outerSixRow (x : Fin 6) : Nat := [62,52,60,63,62,63][x.val]'(by simp)
def outerSix (x y : Fin 6) := (outerSixRow x).testBit y.val = true

theorem outer_six_edges : ∀ i j : Fin 6, outerSix i j ↔
    (j = 0 ∧ (i = 3 ∨ i = 5)) ∨ (j = 1 ∧ i ≠ 1 ∧ i ≠ 2) ∨
    (2 ≤ j ∧ ¬ (i = 1 ∧ j = 3)) := by
  unfold outerSix
  decide

def outerMembership (ten : Bool) (x : Fin 6) : Nat :=
  (if ten then [5,6,0,4,0,0] else [2,5,0,4,0,0])[x.val]'(by split <;> simp)
def outerHits (ten : Bool) (x : Fin 6) : Nat :=
  (if ten then [6,0,4,7,6,7] else [5,0,4,7,5,7])[x.val]'(by split <;> simp)
def outerVal (ten : Bool) (i : Fin 3) (x : Fin 6) :=
  (outerMembership ten x).testBit i.val = true

def outerSupport (ten : Bool) (r : Nat) :=
  ∀ x : Fin 6, r.testBit (8*outerMembership ten x + outerHits ten x) = true

theorem outer_six_codes :
    (outerSupport false 0x00000180002000b0 ∧ outerSupport false 0x00b5018500f100b0 ∧
      outerSupport false 0x0abf0b8f02fb00ba) ∧
    (outerSupport true 0x00014080000000d0 ∧ outerSupport true 0x0001c1a1000000d0 ∧
      outerSupport true 0x0e0fcfaf020a00de) := by
  unfold outerSupport
  decide

set_option maxHeartbeats 1200000 in
theorem outer_six_realizes {ten : Bool} {r : Nat} (h : outerSupport ten r) :
    satisfies (ruleBits r) outerSix (outerVal ten) := by
  have hit : ∀ (b : Bool) (x : Fin 6) (i : Fin 3),
      reaches outerSix (outerVal b i) x ↔ (outerHits b x).testBit i.val = true := by
    unfold reaches outerSix outerVal
    decide
  have sz : ∀ (b : Bool) (x : Fin 6), outerMembership b x < 8 ∧ outerHits b x < 8 := by decide
  intro x
  exact ⟨⟨_,(sz ten x).1⟩,⟨_,(sz ten x).2⟩,fun _ => Iff.rfl,hit ten x,h x⟩

theorem outer_six_image {ten : Bool} {r : Nat} (h : outerSupport ten r)
    (pos : positiveImage outerSix) : ruleImage (ruleBits r) :=
  ⟨6,outerSix,pos,outerVal ten,outer_six_realizes h⟩

theorem outer_six_transfer (lim : fairLimit (fun _ R => ∃ f, mapsOnto R outerSix f)) :
    positiveImage outerSix ∧ fairLimit (fun _ R => ∀ b r, outerSupport b r →
      ∃ P, satisfies (ruleBits r) R P) := by
  let E : LabelledEvent := fun _ R => ∃ f, mapsOnto R outerSix f
  constructor
  · intro no
    obtain ⟨_,_,yes,fail⟩ := fairTypical.possible (P := fun n R => E n R ∧ ¬ E n R)
      (fairTypical.meet (P := E) (Q := fun n R => ¬ E n R) lim no)
    exact fail yes
  apply fairTypical.mono (P := E) (Q := fun _ R => ∀ b r, outerSupport b r →
    ∃ P, satisfies (ruleBits r) R P) lim
  rintro _ _ ⟨f,hf⟩ _ _ h
  exact ⟨_,shadow_rule_pullback hf (outer_six_realizes h)⟩

end RandomKripke
