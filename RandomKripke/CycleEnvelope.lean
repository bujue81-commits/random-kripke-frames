import RandomKripke.MissedBinomial

/-! A separable upper bound for the binomial size transition.
The scale t satisfies t*2^t ≤ n < (t+1)*2^(t+1). -/

namespace RandomKripke

def gapSize (t a : Nat) := (t-a)+(a-t)

def distanceFactor (t a : Nat) := gapSize t a + 1

theorem gap_compare (t a : Nat) (ha : 1 ≤ a) :
    t+1 ≤ 2*a*distanceFactor t a := by
  have h := Nat.mul_le_mul_right (gapSize t a) ha
  unfold distanceFactor
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.one_mul] at h
  unfold gapSize at *
  omega

theorem bin_near (r n k b t D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (ht : 4*D*D+2*D ≤ t) (h : b ≤ k+1) :
    D*binWeight r n k ≤ 2*distanceFactor t b*(r+1)^n := by
  by_cases big : 4*D*D + D ≤ k
  · apply Nat.le_trans (bin_flat r n k D hr hd big)
    exact Nat.mul_le_mul_right _ (by unfold distanceFactor; omega)
  · exact Nat.mul_le_mul (by unfold distanceFactor gapSize; omega) (bin_le _ _ _)

theorem right_envelope (n k r a t D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (ht : 4*D*D+2*D ≤ t) (he : r+1 = 2^a) (ha : t ≤ a)
    (hn : n+1 ≤ (t+1)*2^(t+1)) :
    D*2^(a-t)*binWeight r (n+1) (k+1) ≤
      8*distanceFactor t (k+1)^2*(r+1)^(n+1) := by
  let g := distanceFactor t (k+1)
  have h := bin_near r n k (k+1) t D hr hd ht (Nat.le_refl _)
  have hh := Nat.mul_le_mul (Nat.le_trans hn (Nat.mul_le_mul_right _
    (gap_compare t (k+1) (by omega)))) h
  have hp : 2^(a-t)*2^(t+1) = (r+1)*2 := by
    rw [← Nat.pow_add,show a-t+(t+1) = a+1 by omega,Nat.pow_succ,he]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+1)
  calc
    _ = 2^(a-t)*D*((k+1)*binWeight r (n+1) (k+1)) := by ac_rfl
    _ = 2^(a-t)*((n+1)*(D*binWeight r n k)) := by rw [bin_shift]; ac_rfl
    _ ≤ 2^(a-t)*((2*(k+1)*g*2^(t+1))*(2*g*(r+1)^n)) :=
      Nat.mul_le_mul_left _ hh
    _ = (k+1)*4*g^2*((2^(a-t)*2^(t+1))*(r+1)^n) := by
      rw [Nat.pow_two,show 4 = 2*2 by decide]
      ac_rfl
    _ = _ := by
      rw [hp,Nat.pow_succ (r+1) n,show 8 = 4*2 by decide]
      unfold g
      ac_rfl

theorem left_envelope (n b r a t D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (ht : 4*D*D+2*D ≤ t) (he : r+1 = 2^a) (ha : a ≤ t)
    (hn : t*2^t ≤ n) :
    D*2^(t-a)*binWeight r n b ≤
      8*distanceFactor t b^2*(r+1)^n := by
  let g := distanceFactor t b
  have h := bin_near r (n+1) (b+1) b t D hr hd ht (by omega)
  have cmp : b+1 ≤ 2*t*g := by
    have c := gap_compare b t (by omega)
    rwa [show distanceFactor b t = g by unfold g distanceFactor gapSize; omega] at c
  have hh := Nat.mul_le_mul cmp h
  have hp : 2^(t-a)*(r+1) = 2^t := by
    rw [he,← Nat.pow_add,Nat.sub_add_cancel ha]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+1)
  calc
    _ = 2^(t-a)*D*((n+1)*binWeight r n b) := by ac_rfl
    _ = 2^(t-a)*((b+1)*(D*binWeight r (n+1) (b+1))) := by rw [← bin_shift]; ac_rfl
    _ ≤ 2^(t-a)*((2*t*g)*(2*g*(r+1)^(n+1))) := Nat.mul_le_mul_left _ hh
    _ = (t*(2^(t-a)*(r+1)))*(4*g^2*(r+1)^n) := by
      rw [Nat.pow_succ (r+1) n,Nat.pow_two,show 4 = 2*2 by decide]
      ac_rfl
    _ ≤ _ := by
      rw [hp]
      exact Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))

theorem bin_envelope (n a b t D : Nat) (ha : 0 < a) (hb : 0 < b)
    (hd : 1 ≤ D) (ht : 4*D*D+2*D ≤ t)
    (lo : t*2^t ≤ n) (hi : n < (t+1)*2^(t+1)) :
    D*2^gapSize t a*binWeight (2^a-1) n b ≤
      8*distanceFactor t b^2*(2^a)^n := by
  have h₂ : 2 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (by decide) (i := 1) ha
  have hr : 1 ≤ 2^a-1 := by omega
  have he : 2^a-1+1 = 2^a := by omega
  by_cases h : a ≤ t
  · have hh := left_envelope n b _ a t D hr hd ht he h lo
    rwa [he,← show gapSize t a = t-a by unfold gapSize; omega] at hh
  · have hn : 0 < n := Nat.lt_of_lt_of_le
      (Nat.mul_pos (by omega : 0 < t) (Nat.two_pow_pos _)) lo
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hh := right_envelope n b _ a t D hr hd ht he (by omega) (by omega)
    rwa [he,← show gapSize t a = a-t by unfold gapSize; omega] at hh

def decayTail (n j : Nat) := 2^(n-j)*(2*j*j+8*j+12)
def sizeCost (n t k : Nat) := 2^(n-gapSize t k) * distanceFactor t k^2

theorem tail_step {n j : Nat} (hj : j < n) :
    2^(n-j)*(j+1)^2 + decayTail n (j+1) = decayTail n j := by
  unfold decayTail
  rw [show n-j = n-(j+1)+1 by omega,Nat.pow_succ]
  grind

theorem cost_sum (n t : Nat) (ht : t ≤ n) (hp : 0 < t) :
    prefixSum (sizeCost n t) (n+1) ≤ 24*2^n := by
  have left (k : Nat) (hk : k ≤ t) :
      prefixSum (sizeCost n t) (k+1) ≤ decayTail n (t-k) := by
    induction k with
    | zero =>
      simp only [prefixSum,Nat.zero_add,sizeCost,distanceFactor,gapSize,Nat.sub_zero,
        Nat.zero_sub,decayTail]
      apply Nat.mul_le_mul_left
      have he : (t+1)^2 = t*t+2*t+1 := by grind
      rw [he,Nat.mul_assoc]
      omega
    | succ k ih =>
      have hh := ih (by omega)
      have he := tail_step (n := n) (j := t-(k+1)) (by omega)
      rw [show t-(k+1)+1 = t-k by omega] at he
      rw [prefixSum,sizeCost,distanceFactor,show gapSize t (k+1) = t-(k+1) by
        unfold gapSize; omega,show t-(k+1)+1 = t-k by omega]
      omega
  have right (r : Nat) (hr : t+r ≤ n+1) :
      prefixSum (sizeCost n t) (t+r) + decayTail n r ≤ 24*2^n := by
    induction r with
    | zero =>
      have h := left t (Nat.le_refl _)
      rw [prefixSum,Nat.sub_self] at h
      simp only [Nat.add_zero,decayTail,Nat.sub_zero,Nat.mul_zero,Nat.zero_add,
        Nat.mul_comm (2^n) 12] at h ⊢
      omega
    | succ r ih =>
      have h := ih (by omega)
      have he := tail_step (n := n) (j := r) (by omega)
      rw [Nat.add_succ,prefixSum,sizeCost,distanceFactor,
        show gapSize t (t+r) = r by unfold gapSize; omega]
      omega
  have h := right (n+1-t) (by omega)
  rw [Nat.add_sub_of_le (by omega : t ≤ n+1)] at h
  omega

theorem scale_exists (n T : Nat) (h : T*2^T ≤ n) :
    ∃ t, T ≤ t ∧ t ≤ n ∧ t*2^t ≤ n ∧ n < (t+1)*2^(t+1) := by
  have hn (k : Nat) (hk : k*2^k ≤ n) : k ≤ n :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_left k (show 1 ≤ 2^k from Nat.two_pow_pos k)) hk
  have search (s k : Nat) (hk : k*2^k ≤ n) (hs : n ≤ k+s) :
      ∃ t, k ≤ t ∧ t ≤ n ∧ t*2^t ≤ n ∧ n < (t+1)*2^(t+1) := by
    induction s generalizing k with
    | zero =>
      refine ⟨k,Nat.le_refl _,hn k hk,hk,?_⟩
      by_cases e : (k+1)*2^(k+1) ≤ n
      · have := hn _ e
        omega
      · omega
    | succ s ih =>
      by_cases e : (k+1)*2^(k+1) ≤ n
      · obtain ⟨t,ht,hrest⟩ := ih (k+1) e (by omega)
        exact ⟨t,by omega,hrest⟩
      · exact ⟨k,Nat.le_refl _,hn k hk,hk,by omega⟩
  exact search n T h (by omega)

end RandomKripke
