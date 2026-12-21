import RandomKripke.ShadowEight

/-! A finite witness for one of the remaining seven-row rules. The
probability of obtaining this quotient is a separate hypothesis. -/
namespace RandomKripke
open ProfileRules

-- The order is x, D, T₀, T₁, R₀, R₁. The mark x misses T₁.
def markedSixRow (x : Fin 6) : Nat := [52,61,60,61,62,63][x.val]'(by simp)
def markedSix (x y : Fin 6) := (markedSixRow x).testBit y.val = true

theorem marked_six_edges : ∀ i j : Fin 6, markedSix i j ↔
    (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
    (j = 1 ∧ (i = 4 ∨ i = 5)) ∨ (2 ≤ j ∧ ¬ (i = 0 ∧ j = 3)) := by
  unfold markedSix
  decide

def markedMembership (x : Fin 6) : Nat := [5,7,0,4,0,0][x.val]'(by simp)
def markedHits (x : Fin 6) : Nat := [0,5,4,5,7,7][x.val]'(by simp)
def markedVal (i : Fin 3) (x : Fin 6) := (markedMembership x).testBit i.val = true

def markedSupport (r : Nat) :=
  ∀ x : Fin 6, r.testBit (8*markedMembership x + markedHits x) = true

theorem marked_six_codes : markedSupport 0x2000012000000090 ∧
    markedSupport 0x200001a100000090 ∧ markedSupport 0x6e0e4fef020a00de := by
  unfold markedSupport
  decide

theorem marked_six_realizes {r : Nat} (h : markedSupport r) :
    satisfies (ruleBits r) markedSix markedVal := by
  have hit : ∀ (x : Fin 6) (i : Fin 3),
      reaches markedSix (markedVal i) x ↔ (markedHits x).testBit i.val = true := by
    unfold reaches markedSix markedVal
    decide
  have sz : ∀ x : Fin 6, markedMembership x < 8 ∧ markedHits x < 8 := by decide
  intro x
  exact ⟨⟨_,(sz x).1⟩,⟨_,(sz x).2⟩,fun _ => Iff.rfl,hit x,h x⟩

theorem marked_six_image {r : Nat} (h : markedSupport r) (pos : positiveImage markedSix) :
    ruleImage (ruleBits r) :=
  ⟨6,markedSix,pos,markedVal,marked_six_realizes h⟩

theorem marked_six_transfer {r : Nat} (h : markedSupport r)
    (lim : fairLimit (fun _ R => ∃ f, mapsOnto R markedSix f)) :
    ruleImage (ruleBits r) ∧ fairLimit (fun _ R => ∃ P, satisfies (ruleBits r) R P) := by
  let E : LabelledEvent := fun _ R => ∃ f, mapsOnto R markedSix f
  constructor
  · apply marked_six_image h
    intro no
    obtain ⟨_,_,yes,fail⟩ := fairTypical.possible (P := fun n R => E n R ∧ ¬ E n R)
      (fairTypical.meet (P := E) (Q := fun n R => ¬ E n R) lim no)
    exact fail yes
  apply fairTypical.mono (P := E) (Q := fun _ R => ∃ P, satisfies (ruleBits r) R P) lim
  rintro _ _ ⟨f,hf⟩
  exact ⟨_,shadow_rule_pullback hf (marked_six_realizes h)⟩

end RandomKripke
