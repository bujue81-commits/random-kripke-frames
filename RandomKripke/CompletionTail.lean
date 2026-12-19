import RandomKripke.AsymmetricCraig

/-! Given a successful k-set, the number of outside rows blank on it
has binomial law with integer mean k. Compare opposite points about k-1/2
and use bin_flat to discard a short interval around k. -/
namespace RandomKripke

theorem bin_reflect (r n k : Nat) (hr : 1 ≤ r) (hn : n = k*(r+1))
    (i : Nat) (hi : i < k) :
    binWeight r n (k-1-i) ≤ binWeight r n (k+i) := by
  induction i with
  | zero => exact bin_peak r n k hr hn _
  | succ i ih =>
    have prev := ih (by omega)
    let a := k-1-(i+1)
    let b := k+i
    have en : n = k*r+k := by rw [hn,Nat.mul_add,Nat.mul_one]
    have big := Nat.le_mul_of_pos_right k hr
    have pa : 0 < n-a := by unfold a; omega
    have pb : 0 < (b+1)*r := Nat.mul_pos (Nat.succ_pos _) hr
    have cmp : (a+1)*r*((b+1)*r) ≤ (n-a)*(n-b) := by
      have va : n-a = k*r+(i+2) := by unfold a; omega
      have vb : n-b+i = k*r := by unfold b; omega
      have ka : a+1+(i+1) = k := by unfold a; omega
      have kb : b+1 = k+(i+1) := by unfold b; omega
      have sq : (a+1)*(b+1)+(i+1)^2 = k*k := by rw [kb,← ka]; grind
      have sq' : (n-a)*(n-b)+i*i = k*r*(k*r)+2*(n-b) := by rw [va,← vb]; grind
      have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ i) (Nat.le_succ i))
        (show 1 ≤ r*r by exact Nat.mul_pos hr hr)
      have eq := congrArg (· * (r*r)) sq
      rw [Nat.pow_two] at eq
      grind
    have h := Nat.mul_le_mul cmp prev
    rw [show k-1-i = a+1 by unfold a; omega] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pa pb)
    calc
      _ = (b+1)*r*((n-a)*binWeight r n a) := by unfold a; ac_rfl
      _ = (a+1)*r*((b+1)*r)*binWeight r n (a+1) := by rw [← bin_adjacent]; ac_rfl
      _ ≤ _ := h
      _ = _ := by
        change (n-a)*(n-b)*binWeight r n b = (n-a)*((b+1)*r)*binWeight r n (b+1)
        rw [Nat.mul_assoc,Nat.mul_assoc,bin_adjacent]

theorem prefix_shift (f : Nat → Nat) (a b : Nat) :
    prefixSum f (a+b) = prefixSum f a + prefixSum (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [prefixSum]
  | succ b ih => rw [← Nat.add_assoc,prefixSum,ih,prefixSum.eq_2 (fun i => f (a+i)) b,Nat.add_assoc]

theorem prefix_reverse (f : Nat → Nat) (k : Nat) :
    prefixSum f k = prefixSum (fun i => f (k-1-i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixSum,prefix_push,ih,Nat.add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,← Nat.sub_sub, Nat.sub_right_comm k _ 1]

theorem bin_below_threshold (r n k c : Nat) (hr : 1 ≤ r) (hn : n = k*(r+1))
    (hc : 0 < c) (wide : 4*(8*c)*(8*c)+8*c ≤ k) :
    4*prefixSum (binWeight r n) (k+c) ≤ 3*(r+1)^n := by
  let f := binWeight r n
  have half : 2*prefixSum f k ≤ (r+1)^n := by
    have u := bin_total r n (k+k)
    rw [prefix_shift] at u
    have v : prefixSum f k ≤ prefixSum (fun i => f (k+i)) k := by
      rw [prefix_reverse f k]
      exact prefix_mono _ (bin_reflect r n k hr hn)
    change prefixSum f k + prefixSum (fun i => f (k+i)) k ≤ _ at u
    omega
  have band : 4*prefixSum (fun i => f (k+i)) c ≤ (r+1)^n := by
    have u : prefixSum (fun i => f (k+i)) c ≤ c*f k := by
      suffices ∀ t, prefixSum (fun i => f (k+i)) t ≤ t*f k from this c
      intro t
      induction t with
      | zero => simp [prefixSum]
      | succ t ih =>
        rw [prefixSum,Nat.succ_mul]
        exact Nat.add_le_add ih (bin_peak _ _ _ hr hn _)
    have flat := bin_flat r n k (8*c) hr (by omega) wide
    change 8*c*f k ≤ _ at flat
    rw [Nat.mul_assoc] at flat
    omega
  change 4*prefixSum f (k+c) ≤ _
  rw [prefix_shift]
  omega

end RandomKripke
