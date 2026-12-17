import Std

/-! Point probabilities for a binomial with success weight one and
failure weight r. All bounds are on integer numerators. -/

namespace RandomKripke

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem prefix_push (f : Nat → Nat) (n : Nat) :
    prefixSum f (n+1) = f 0 + prefixSum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum, ih, prefixSum.eq_2 (fun i => f (i+1)) n, Nat.add_assoc]

theorem prefix_scale (f : Nat → Nat) (c n : Nat) :
    prefixSum (fun i => c * f i) n = c * prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum,ih,prefixSum,Nat.mul_add]

theorem prefix_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    prefixSum f n ≤ prefixSum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [prefixSum,prefixSum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

def subChoices : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => subChoices n k + subChoices n (k+1)

theorem choices_above {n k : Nat} (h : n < k) : subChoices n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [subChoices] <;> omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [subChoices, ih (by omega), ih (by omega), Nat.add_zero]

theorem choices_shift (n k : Nat) :
    (k+1)*subChoices (n+1) (k+1) = (n+1)*subChoices n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [subChoices]
  | succ n ih =>
    rw [subChoices,Nat.mul_add,ih k]
    cases k with
    | zero => cases n <;> simp [subChoices] <;> omega
    | succ k =>
      rw [Nat.succ_mul (k+1),ih k,subChoices.eq_4 n k]
      grind

def binWeight (r n k : Nat) := subChoices n k * r^(n-k)

theorem bin_above {n k : Nat} (r : Nat) (h : n < k) : binWeight r n k = 0 := by
  simp [binWeight,choices_above h]

theorem bin_zero (r n : Nat) : binWeight r n 0 = r^n := by
  cases n <;> simp [binWeight,subChoices]

theorem bin_step (r n k : Nat) :
    binWeight r (n+1) (k+1) = binWeight r n k + r * binWeight r n (k+1) := by
  unfold binWeight
  rw [subChoices,Nat.add_mul,Nat.succ_sub_succ]
  by_cases h : n < k+1
  · simp [choices_above h]
  · rw [show n-k = n-(k+1)+1 by omega,Nat.pow_succ]
    ac_rfl

theorem bin_shift (r n k : Nat) :
    (k+1)*binWeight r (n+1) (k+1) = (n+1)*binWeight r n k := by
  unfold binWeight
  rw [← Nat.mul_assoc,choices_shift,Nat.succ_sub_succ,Nat.mul_assoc]

theorem bin_adjacent (r n k : Nat) :
    (k+1)*r*binWeight r n (k+1) = (n-k)*binWeight r n k := by
  have h := bin_shift r n k
  rw [bin_step,Nat.mul_add,← Nat.mul_assoc] at h
  rw [Nat.succ_mul k (binWeight r n k),Nat.succ_mul n] at h
  rw [Nat.sub_mul]
  omega

theorem bin_total_step (r n s : Nat) :
    prefixSum (binWeight r (n+1)) (s+1) =
      prefixSum (binWeight r n) s + r*prefixSum (binWeight r n) (s+1) := by
  induction s with
  | zero => simp [prefixSum,bin_zero,Nat.pow_succ,Nat.mul_comm]
  | succ s ih =>
    rw [prefixSum,ih,bin_step]
    simp only [prefixSum.eq_2]
    grind

theorem bin_total (r n s : Nat) : prefixSum (binWeight r n) s ≤ (r+1)^n := by
  induction n generalizing s with
  | zero =>
    induction s with
    | zero => simp [prefixSum]
    | succ s ih =>
      cases s with
      | zero => simp [prefixSum,bin_zero]
      | succ s => rw [prefixSum,bin_above r (by omega),Nat.add_zero]; exact ih
  | succ n ih =>
    cases s with
    | zero => exact Nat.zero_le _
    | succ s =>
      rw [bin_total_step,Nat.pow_succ,Nat.mul_comm _ (r+1),Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (ih _)

theorem bin_le (r n k : Nat) : binWeight r n k ≤ (r+1)^n := by
  have h := bin_total r n (k+1)
  rw [prefixSum] at h
  omega

/-- A block on one side of k has each term at least half the central one. -/
theorem bin_step_lower (r n j D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (big : 4*D*D ≤ j+1) (h : (j+1)*(r+1) ≤ n+D*(r+1)) :
    (2*D-1)*binWeight r n j ≤ 2*D*binWeight r n (j+1) := by
  have e : (2*D-1)*((j+1)*r) ≤ 2*D*(n-j) := by
    have h₁ := Nat.mul_le_mul_left (2*D) h
    have h₂ := Nat.mul_le_mul_right r big
    have h₃ := Nat.mul_le_mul_left (D*D) hr
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < j+1) hr)
  calc
    _ = ((2*D-1)*((j+1)*r))*binWeight r n j := by ac_rfl
    _ ≤ (2*D*(n-j))*binWeight r n j := Nat.mul_le_mul_right _ e
    _ = _ := by rw [Nat.mul_assoc,← bin_adjacent]; ac_rfl

theorem bin_step_down (r n j D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (big : 4*D*D ≤ j+1) (h : n ≤ (j+D)*(r+1)) :
    (2*D-1)*binWeight r n (j+1) ≤ 2*D*binWeight r n j := by
  by_cases lo : n < j+1
  · rw [bin_above r lo,Nat.mul_zero]
    exact Nat.zero_le _
  have e : (2*D-1)*(n-j) ≤ 2*D*((j+1)*r) := by
    have h₁ := Nat.mul_le_mul_left (2*D-1) (show n-j ≤ (j+1)*r + D*(r+1) by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at h ⊢
      omega)
    apply Nat.le_trans h₁
    have h₂ := Nat.mul_le_mul_right r big
    have h₃ := Nat.mul_le_mul_left (D*D) hr
    rw [Nat.sub_mul]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at h₂ h₃ ⊢
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n-j)
  calc
    _ = ((2*D-1)*(n-j))*binWeight r n (j+1) := by ac_rfl
    _ ≤ (2*D*((j+1)*r))*binWeight r n (j+1) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [Nat.mul_assoc,bin_adjacent]; ac_rfl

theorem block_lower (D : Nat) (hd : 0 < D) (f : Nat → Nat)
    (h : ∀ i, i < D → (2*D-1)*f i ≤ 2*D*f (i+1)) :
    D*f 0 ≤ 2 * prefixSum f D := by
  have pt (i : Nat) (hi : i ≤ D) : (2*D-i)*f 0 ≤ 2*D*f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht := h i hi
      have hh := ih (by omega)
      rw [Nat.sub_mul] at hh ht ⊢
      rw [Nat.one_mul] at ht
      rw [Nat.succ_mul i]
      by_cases hle : f i ≤ f 0
      · omega
      · have hmove := Nat.mul_le_mul_left (2*D-1) (by omega : f 0 ≤ f i)
        rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at hmove
        omega
  have hs (s : Nat) (h : s ≤ D) : s*f 0 ≤ 2 * prefixSum f s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hh := ih (by omega)
      have he : f 0 ≤ 2*f s := by
        apply Nat.le_of_mul_le_mul_left _ hd
        rw [Nat.mul_left_comm D 2,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : D ≤ 2*D-s)) (pt s (by omega))
      rw [prefixSum,Nat.succ_mul]
      omega
  exact hs D (Nat.le_refl _)

theorem bin_flat (r n k D : Nat) (hr : 1 ≤ r) (hd : 1 ≤ D)
    (big : 4*D*D+D ≤ k) : D*binWeight r n k ≤ 2*(r+1)^n := by
  by_cases left : k*(r+1) ≤ n
  · let f := fun i => binWeight r n (k+i)
    have h (i : Nat) (hi : i < D) : (2*D-1)*f i ≤ 2*D*f (i+1) := by
      apply bin_step_lower r n (k+i) D hr hd (by omega)
      rw [Nat.add_assoc,Nat.add_mul]
      have ht := Nat.mul_le_mul_right (r+1) (show i+1 ≤ D from hi)
      omega
    have bound (s : Nat) : prefixSum f s ≤ prefixSum (binWeight r n) (k+s) := by
      induction s with
      | zero => exact Nat.zero_le _
      | succ s ih =>
        rw [prefixSum,Nat.add_succ,prefixSum.eq_2 (binWeight r n)]
        exact Nat.add_le_add ih (Nat.le_refl _)
    exact Nat.le_trans (block_lower D hd f h)
      (Nat.mul_le_mul_left 2 (Nat.le_trans (bound D) (bin_total r n _)))
  · let f := fun i => binWeight r n (k-i)
    have h (i : Nat) (hi : i < D) : (2*D-1)*f i ≤ 2*D*f (i+1) := by
      have he := Nat.mul_le_mul_right (r+1) (show k ≤ k-(i+1)+D by omega)
      unfold f
      rw [show k-i = k-(i+1)+1 by omega]
      exact bin_step_down r n _ D hr hd (by omega) (by omega)
    have bound (s : Nat) (hs : s ≤ D) :
        prefixSum f s + prefixSum (binWeight r n) (k-s+1) = prefixSum (binWeight r n) (k+1) := by
      induction s with
      | zero => simp [prefixSum]
      | succ s ih =>
        have hi := ih (by omega)
        rw [prefixSum.eq_2 (binWeight r n) (k-s)] at hi
        rw [prefixSum,show k-(s+1)+1 = k-s by omega]
        unfold f at *
        omega
    have hh := bound D (by omega)
    have ht := bin_total r n (k+1)
    exact Nat.le_trans (block_lower D hd f h) (Nat.mul_le_mul_left 2 (by omega))

end RandomKripke
