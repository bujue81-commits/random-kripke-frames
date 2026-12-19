import RandomKripke.SingletonSizes

/-! A reserve subset of size l must be chosen within t of the n internal
vertices. If it is independent and all other internal sources hit it,
the relevant edge count after fixing the subset is (2^l - 1)^(n-l). -/
namespace RandomKripke

theorem reserve_choice_discount {t n a b : Nat} (size : t ≤ n) (ab : a ≤ b)
    (ratio : b*t ≤ a*n) (l : Nat) :
    b^l * subChoices t l ≤ a^l * subChoices n l := by
  induction l generalizing t n with
  | zero => simp [choices_zero]
  | succ l ih =>
    cases t with
    | zero => simp [choices_above (Nat.succ_pos l)]
    | succ t =>
      cases n with
      | zero => omega
      | succ n =>
        have prev : b*t ≤ a*n := by
          rw [Nat.mul_succ, Nat.mul_succ] at ratio
          omega
        apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos l)
        rw [Nat.mul_left_comm,choices_shift,Nat.mul_left_comm (l+1),choices_shift,
          Nat.pow_succ,Nat.pow_succ]
        calc
          _ = b*(t+1)*(b^l*subChoices t l) := by ac_rfl
          _ ≤ a*(n+1)*(a^l*subChoices n l) :=
            Nat.mul_le_mul ratio (ih (by omega) prev)
          _ = _ := by ac_rfl

/-- Clearing denominators gives an expected count at most (a/b)^l
for fixed l, when n and b are positive. -/
theorem reserve_kernel_weight {t n a b : Nat} (size : t ≤ n) (ab : a ≤ b)
    (ratio : b*t ≤ a*n) (l : Nat) :
    b^l * (subChoices t l * (2^l-1)^(n-l)) ≤ a^l * (2^l)^n := by
  have bound := bin_le (2^l-1) n l
  rw [Nat.sub_add_cancel (show 1 ≤ 2^l from Nat.two_pow_pos _)] at bound
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (reserve_choice_discount size ab ratio l))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ bound

end RandomKripke
