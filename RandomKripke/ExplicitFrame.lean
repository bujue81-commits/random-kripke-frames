import RandomKripke.NoncentralLimit

/-! A concrete countable base for the separation argument. Each ordered pair
uses a bit of its larger endpoint. Bit zero of a vertex specifies its loop. -/

namespace RandomKripke

def bitFrame (x y : Nat) : Prop :=
  if x < y then y.testBit (2*x+1) = true
  else if y < x then x.testBit (2*y+2) = true
  else x.testBit 0 = true

theorem prescribed_bits (P : Nat → Prop) (n : Nat) :
    ∃ w : Nat, ∀ i : Nat, w.testBit i = true ↔ i < n ∧ P i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    by_cases h : P n
    · refine ⟨w ||| 2^n, ?_⟩
      intro i
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, hw]
      by_cases e : n = i
      · subst i
        simp [h]
      · simp [e, show i < n+1 ↔ i < n by omega]
    · refine ⟨w, ?_⟩
      intro i
      rw [hw]
      by_cases e : n = i
      · subst i
        simp [h]
      · rw [show i < n+1 ↔ i < n by omega]

theorem bit_frame_extensions : realizesExtensions bitFrame := by
  intro n incoming outgoing loop
  let P := fun j : Nat => (j = 0 ∧ loop) ∨
    (∃ i, j = 2*i+1 ∧ incoming i) ∨ (∃ i, j = 2*i+2 ∧ outgoing i)
  obtain ⟨w,hw⟩ := prescribed_bits P (2*n+1)
  let z := 2^(2*n+1) ||| w
  have hz : n ≤ z := Nat.le_trans
    (Nat.le_trans (by omega : n ≤ 2*n+1) (Nat.le_of_lt Nat.lt_two_pow_self)) Nat.left_le_or
  have bits (i : Nat) (hi : i < 2*n+1) : z.testBit i = true ↔ P i := by
    simp [z,Nat.testBit_or,hw,hi,show 2*n+1 ≠ i by omega]
  refine ⟨z,hz,?_,?_⟩
  · simp only [bitFrame, Nat.lt_irrefl, ↓reduceIte, bits 0 (by omega)]
    simp [P]
  · intro x hx
    have lt : x < z := Nat.lt_of_lt_of_le hx hz
    simp only [bitFrame, lt, Nat.not_lt.mpr (Nat.le_of_lt lt), ↓reduceIte,
      bits _ (by omega : 2*x+1 < 2*n+1), bits _ (by omega : 2*x+2 < 2*n+1), P]
    constructor
    · constructor
      · rintro (⟨h,_⟩ | ⟨i,h,hi⟩ | ⟨i,h,_⟩)
        · omega
        · rwa [show x = i by omega]
        · omega
      · exact fun h => Or.inr (Or.inl ⟨x,rfl,h⟩)
    · constructor
      · rintro (⟨h,_⟩ | ⟨i,h,_⟩ | ⟨i,h,hi⟩)
        · omega
        · omega
        · rwa [show x = i by omega]
      · exact fun h => Or.inr (Or.inr ⟨x,rfl,h⟩)

theorem bit_frame_image_iff {m : Nat} (S : Fin m → Fin m → Prop) :
    (∃ f, mapsOnto bitFrame S f) ↔ hasCentre S :=
  extension_image_iff bit_frame_extensions S

theorem bit_frame_gap
    (hc : ∀ m, 2 ≤ m → fairLimit (fun _ R => ¬ missedCycle R m))
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m,
        fairLimit (fun _ R => ∃ f, mapsOnto R (fill (cycle m) (some i)) f))
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid bitFrame b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  fair_gap_from_cycles bit_frame_extensions hc hp useU Γ hs

end RandomKripke
