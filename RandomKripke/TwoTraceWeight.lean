import RandomKripke.MissedBinomial

namespace RandomKripke

/-- For a specified pair of forbidden singleton words, sum over the
choices of the s columns. Normalize by (2^s)^n for the probability bound.
The external choice of the pair within the columns is still to be counted. -/
theorem two_trace_weight (n s : Nat) (hs : 1 ≤ s) (hn : s ≤ n) :
    2^s * (subChoices n s * (2^s - 2)^(n-s)) ≤ (2^s)^n := by
  let r := 2^(s-1) - 1
  have hr : r+1 = 2^(s-1) := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have e : 2^s = 2*(r+1) := by
    rw [hr, Nat.mul_comm, ← Nat.pow_succ, show (s-1).succ = s by omega]
  have f : 2^s - 2 = 2*r := by omega
  rw [f, Nat.mul_pow, show (2^s)^n = 2^n * (r+1)^n by rw [e, Nat.mul_pow]]
  have b := Nat.mul_le_mul_left (2^n) (bin_le r n s)
  unfold binWeight at b
  rw [show 2^n = 2^s * 2^(n-s) by rw [← Nat.pow_add, Nat.add_sub_of_le hn]] at b ⊢
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using b

end RandomKripke
