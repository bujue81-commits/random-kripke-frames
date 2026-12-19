import RandomKripke.SingletonClasses

/-! The number of choices in each overlap class pays for the relative
probability bound. We only need the subsequence k = 2m, n = k 2^k. -/
namespace RandomKripke

theorem choices_zero (n : Nat) : subChoices n 0 = 1 := by cases n <;> rfl

theorem choices_diag (n : Nat) : subChoices n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [subChoices,ih,choices_above (by omega : n < n+1),Nat.add_zero]

theorem choices_mono {a b : Nat} (h : a ≤ b) (j : Nat) :
    subChoices a j ≤ subChoices b j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    cases j with
    | zero => simp [choices_zero]
    | succ j =>
      rw [show a+d.succ = (a+d)+1 from rfl,subChoices]
      omega

theorem choices_adj (n j : Nat) :
    (j+1)*subChoices n (j+1) = (n-j)*subChoices n j := by
  simpa [binWeight] using bin_adjacent 1 n j

theorem choices_upper (n j : Nat) : subChoices n j ≤ n^j := by
  induction j with
  | zero => simp [choices_zero]
  | succ j ih =>
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < j+1 by omega))
      (Nat.le_trans (Nat.le_of_eq (choices_adj _ _)) (Nat.mul_le_mul (Nat.sub_le _ _) ih))

theorem choices_back (k j d : Nat) (e : j+d = k) : subChoices k j ≤ k^d := by
  induction d generalizing j with
  | zero => simp [show j = k by omega,choices_diag]
  | succ d ih =>
    rw [Nat.pow_succ']
    calc
      _ ≤ (k-j)*subChoices k j := Nat.le_mul_of_pos_left _ (by omega)
      _ = (j+1)*subChoices k (j+1) := (choices_adj _ _).symm
      _ ≤ _ := Nat.mul_le_mul (by omega) (ih (j+1) (by omega))

theorem choices_ratio (n k d j : Nat) (e : j+d = k) :
    (n-k)^j * subChoices n d ≤ k^j * subChoices n k := by
  induction j generalizing d with
  | zero => simp [show d = k by omega]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ' (m := k),Nat.mul_assoc k]
    calc
      _ ≤ (n-k)^j * ((n-d)*subChoices n d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (d+1)*((n-k)^j*subChoices n (d+1)) := by rw [← choices_adj,Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul (by omega) (ih (d+1) (by omega))

structure TraceScale (n k m : Nat) : Prop where
  pos : 0 < k
  even : m+m = k
  size : n = k*2^k
  room : 8*k^4 ≤ 2^m

variable {n k m : Nat}

theorem trace_room_linear (h : TraceScale n k m) : 8*k ≤ 2^m :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 4 ≠ 0) k)) h.room

theorem trace_room_full (h : TraceScale n k m) : 4*k+2 ≤ 2^k := by
  have := h.pos
  have e := h.even
  exact Nat.le_trans (Nat.le_trans (by omega) (trace_room_linear h))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem trace_many (h : TraceScale n k m) : k+k ≤ n := by
  have := (trace_room_full h)
  rw [h.size,← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem trace_far_size (h : TraceScale n k m) (j d : Nat) (e : j+d = k) (hj : j ≤ m) :
    (if j = 0 then 1 else k) * overlapCount n k j d * (2^j)^j ≤ subChoices n k := by
  by_cases z : j = 0
  · subst j
    simp only [↓reduceIte,choices_zero,Nat.one_mul,Nat.pow_zero,Nat.mul_one,overlapCount,
      show d = k by omega]
    exact choices_mono (Nat.sub_le _ _) _
  have hk := h.pos
  have b : k*k*k*2^j ≤ n-k := by
    have u : k*k*k ≤ 2^m := by
      rw [← Nat.pow_two,← Nat.pow_succ]
      have := Nat.pow_le_pow_right hk (by decide : 3 ≤ 4)
      exact Nat.le_trans this (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) h.room)
    have a := Nat.mul_le_mul u (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    rw [← Nat.pow_add,h.even] at a
    have two : 2 ≤ k := by have := h.even; omega
    have c := Nat.mul_le_mul_right (2^k) two
    have v : k ≤ 2^k := Nat.le_trans (by omega) (trace_room_full h)
    have := h.size
    omega
  rw [ite_eq_right z,overlapCount]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := j) (show 0 < n-k by have := (trace_many h); omega))
  have f := Nat.le_trans (Nat.mul_le_mul_left ((n-k)^j) (choices_mono (Nat.sub_le n k) d))
    (choices_ratio n k d j e)
  calc
    _ = (k*subChoices k j*(2^j)^j)*((n-k)^j*subChoices (n-k) d) := by ac_rfl
    _ ≤ (k^j*k^j*(2^j)^j)*(k^j*subChoices n k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.le_self_pow z _) (choices_upper _ _))) f
    _ = (k*k*k*2^j)^j*subChoices n k := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b j)

theorem trace_near_size (h : TraceScale n k m) (j d : Nat) (e : j+d = k)
    (hj : m ≤ j) (hd : d ≠ 0) :
    k*k*overlapCount n k j d ≤ (2^j*(2^k-1))^d := by
  have hp := (trace_room_full h)
  have a : k*k*k*(n-k) ≤ 2^j*(2^k-1) := by
    have u := Nat.le_trans h.room (Nat.pow_le_pow_right (by decide) hj)
    have f : n-k = k*(2^k-1) := by rw [Nat.mul_sub,Nat.mul_one,← h.size]
    rw [f,← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_succ,← Nat.pow_succ]
    apply Nat.mul_le_mul_right; change k^4 ≤ 2^j; omega
  unfold overlapCount
  apply Nat.le_trans _ (Nat.pow_le_pow_left a d)
  rw [Nat.mul_pow,Nat.mul_pow,show k*k = k^2 by rw [Nat.pow_two]]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_self_pow hd _) (Nat.mul_le_mul
    (choices_back _ _ _ e) (choices_upper _ _))

end RandomKripke
