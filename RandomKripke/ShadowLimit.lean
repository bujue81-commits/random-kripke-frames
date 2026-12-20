import RandomKripke.ShadowMoments

/-! Every sparse omission list produces a fixed bounded-morphic image
with probability tending to one, at all sample sizes. -/
namespace RandomKripke
variable {n m a b H T : Nat}

theorem shadow_rate (E : Omissions m) (sp : shadowSparse E) (hm : 0 < m)
    (r : ShadowRoom n m a b H T) (hb : 0 < b) (room : m*a*b+a ≤ n) :
    T * fairFailures (fun _ R => ∃ f, mapsOnto R (shadowFrame E) f) n ≤ 7*wordCount n := by
  let P := packedLayout room
  let z : Fin b := ⟨0,hb⟩
  have hl : 0 < (selections z (slots m a)).length := by
    rw [selections_length]; exact Nat.pow_pos hb
  simpa only [eventCount,Classical.not_not,fairFailures] using
    shadow_moments _ hl (shadowDenom E a) T (shadowStart P E) (fun s => shadowReady P s E)
      (fun w => ∃ f, mapsOnto (fairRows n w) (shadowFrame E) f)
      (fun _ _ _ h => h.1) (fun _ _ _ h => ⟨_,shadow_map r.pos h⟩)
      (fun t _ => shadow_first P E sp r t) (fun t _ => shadow_second P E sp hm r z t)

theorem shadow_scale (m T s n : Nat) (hm : 0 < m)
    (hs : 4 ≤ s)
    (h₁ : 4*(3*m) + (m*(3*m)+3*m+1) ≤ s)
    (h₂ : T*(m*(3*m)*m) ≤ s)
    (h₃ : T*((2*m+1)*(2*m+1))*2^(6*m-1) ≤ s)
    (h₄ : (T+1)*(m*(3*m)) ≤ s)
    (lo : 2^((6*m-1)*s) ≤ n) (hi : n ≤ 2^((6*m-1)*(s+1))) :
    ∃ a b H, ShadowRoom n m a b H T ∧ 0 < b ∧ m*a*b+a ≤ n := by
  let a := 3*m*s
  let H := (6*m-3)*s
  let b := 2^(H+s)
  have pos : 0 < a := Nat.mul_pos (by omega) (by omega)
  have base : 0 < b := Nat.two_pow_pos _
  have exp : H+s+s = (6*m-1)*s := by
    rw [show 6*m-1 = 6*m-3+1+1 by omega,Nat.succ_mul,Nat.succ_mul]
  have twice : (6*m-1)*s+s = 2*a := by
    rw [← Nat.succ_mul,show (6*m-1).succ=6*m by omega]
    unfold a
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have le : s ≤ a := by
    simpa [a] using Nat.mul_le_mul_right s (by omega : 1 ≤ 3*m)
  have twiceS : 2*s ≤ a := Nat.mul_le_mul_right s (by omega)
  have nlo : b*2^s ≤ n := by unfold b; rw [← Nat.pow_add,exp]; exact lo
  have square := square_le_power s hs
  have bound : 4*a+(m*a+a+1) ≤ 2^s := by
    have lim := Nat.le_trans (Nat.mul_le_mul_right s h₁) square
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul] at lim
    simp only [Nat.mul_assoc] at lim
    unfold a
    simp only [Nat.mul_assoc]
    omega
  have pools : (T+1)*(m*a) ≤ 2^s := by
    have h := Nat.le_trans (Nat.mul_le_mul_right s h₄) square
    simpa only [a,Nat.mul_assoc] using h
  refine ⟨a,b,H,⟨pos,?_,?_,?_,?_,?_⟩,base,?_⟩
  · have h := Nat.mul_le_mul_left (2^a) bound
    rw [Nat.mul_add,← Nat.pow_add] at h
    have lower := Nat.mul_le_mul_right (m*a+a+1) (show 1 ≤ 2^a from Nat.two_pow_pos _)
    rw [Nat.one_mul] at lower
    rw [Nat.pow_succ,show 2^a*2*(2*a) = 2^a*(4*a) by rw [show 4=2*2 by decide]; ac_rfl]
    apply Nat.le_trans _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega :
      a+s ≤ (6*m-1)*s)) lo)
    omega
  · apply Nat.le_trans _ (Nat.le_trans square (Nat.pow_le_pow_right (by decide) le))
    apply Nat.le_trans _ (Nat.mul_le_mul_right s h₂)
    unfold a
    exact Nat.le_of_eq (by ac_rfl)
  · rw [← twice,Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi))
    rw [Nat.mul_succ,Nat.pow_add]
    have h := Nat.le_trans h₃ (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h)
  · have e : 3*(2*m-1) = 6*m-3 := by omega
    unfold a H
    rw [← e]
    exact Nat.le_of_eq (by ac_rfl)
  · unfold b
    rw [Nat.pow_add,Nat.mul_comm (2^H)]
    exact Nat.mul_le_mul_right _ pools
  have h : m*a+a ≤ 2^s := by omega
  have k := Nat.mul_le_mul_right a (show 1 ≤ b from base)
  rw [Nat.one_mul] at k
  have p := Nat.mul_le_mul_left b h
  rw [Nat.mul_add,Nat.mul_comm b (m*a)] at p
  omega

theorem fair_shadow (E : Omissions m) (sp : shadowSparse E) (hm : 0 < m) :
    fairLimit (fun _ R => ∃ f, mapsOnto R (shadowFrame E) f) := by
  intro k _
  let T := 7*k+1
  let r := 6*m-1
  let s₀ := 4 + (4*(3*m) + (m*(3*m)+3*m+1)) + T*(m*(3*m)*m) +
    T*((2*m+1)*(2*m+1))*2^r + (T+1)*(m*(3*m))
  refine ⟨2^(r*s₀),?_⟩
  intro n hn
  let s := n.log2/r
  have pos : 0 < r := by unfold r; omega
  have start : s₀ ≤ s := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_comm]
    exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn))).mpr hn)
  have lo : 2^(r*s) ≤ n := (Nat.le_log2
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn))).mp (Nat.mul_div_le _ _)
  have hi : n ≤ 2^(r*(s+1)) := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ _ pos))
  unfold s₀ r at start
  obtain ⟨a,b,H,room,hb,pack⟩ := shadow_scale m T s n hm (by omega) (by omega)
    (by omega) (by omega) (by omega) lo hi
  have h := shadow_rate E sp hm room hb pack
  have w : 0 < wordCount n := Nat.two_pow_pos _
  unfold T at h
  rw [Nat.succ_mul, Nat.mul_assoc] at h
  change _ < wordCount n
  by_cases zero : fairFailures (fun _ R => ∃ f, mapsOnto R (shadowFrame E) f) n = 0
  · rw [zero,Nat.mul_zero]; exact w
  omega

end RandomKripke
