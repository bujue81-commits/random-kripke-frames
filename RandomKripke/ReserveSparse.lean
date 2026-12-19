import RandomKripke.SingletonSizes

/-! Integer bounds used in the selection of sparse rows.
There are 2^(t+1) words on t reserve positions and a mark. Selecting
a prescribed mark and exactly j reserve hits allows subChoices t j words.
No independence between distinct placements is needed for these bounds. -/
namespace RandomKripke

theorem choices_power_lower {t j q : Nat} (room : j*q ≤ t) :
    q^j ≤ subChoices t j := by
  induction j generalizing t with
  | zero => simp [choices_zero]
  | succ j ih =>
    by_cases z : q = 0
    · simp [z]
    rw [Nat.succ_mul] at room
    cases t with
    | zero => omega
    | succ t =>
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      rw [choices_shift,Nat.pow_succ',← Nat.mul_assoc]
      exact Nat.mul_le_mul (by rw [Nat.succ_mul]; omega) (ih (by omega))

/-- At scale n = k 2^k this bounds twice the expected number of qualified
rows among n independent trials from below by k 2^(2q). -/
theorem reserve_pool_supply {h q k t j u : Nat} (hq : q = 2^h)
    (hi : t ≤ k+2*q) (room : j*q ≤ u) (many : 4*q ≤ h*j) :
    k * 2^(2*q) * 2^t ≤ k * 2^k * subChoices u j := by
  have f : 2^(h*j) ≤ subChoices u j := by
    rw [Nat.pow_mul,← hq]
    exact choices_power_lower room
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2^k) f)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem reserve_sparse_supply {h q k t j : Nat} (hq : q = 2^h) (hk : k = q*q)
    (lo : k ≤ t) (hi : t ≤ k+2*q) (small : j ≤ q) (many : 4*q ≤ h*j) :
    k * 2^(2*q) * 2^t ≤ k * 2^k * subChoices t j := by
  exact reserve_pool_supply hq hi
    (Nat.le_trans (Nat.mul_le_mul_right _ small) (hk ▸ lo : q*q ≤ t)) many

/-- A block of m independent words with a good and c bad choices per word.
If its mean number of successes is at least B, the fraction with none is
at most 1/(B+1). -/
theorem reserve_block_bound (a c m B : Nat) (pos : 0 < a+c) (large : B*(a+c) ≤ m*a) :
    (B+1)*c^m ≤ (a+c)^m := by
  have bern (i : Nat) : (i*a+c)*c^i ≤ c*(a+c)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,Nat.pow_succ,Nat.pow_succ,
        show i*a+a+c = i*a+c+a by omega,← Nat.mul_assoc, Nat.add_mul]
      have cmp := Nat.mul_le_mul_left a
        (Nat.pow_le_pow_left (show c ≤ a+c by omega) i)
      apply Nat.le_trans (Nat.mul_le_mul_right c (Nat.add_le_add ih cmp))
      exact Nat.le_of_eq (by rw [← Nat.add_mul,Nat.add_comm c]; ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+c by omega)
  have add := Nat.mul_le_mul_right (c^m) (show (a+c)*(B+1) ≤ m*a+c+a by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ B]; omega)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans add
  rw [Nat.add_mul,Nat.add_mul a c,Nat.add_comm (a * (a+c)^m)]
  exact Nat.add_le_add (bern m) (Nat.mul_le_mul_left a
    (Nat.pow_le_pow_left (show c ≤ a+c by omega) m))

/-- Count pairs with one distinguished common position. Dividing by
the number of ordered pairs gives the collision union bound j^2/t. -/
theorem reserve_collision_weight (t j : Nat) :
    (t+1)*((t+1)*subChoices t j ^ 2) = (j+1)^2*subChoices (t+1) (j+1)^2 := by
  rw [← Nat.mul_pow,choices_shift, Nat.mul_pow, Nat.pow_two (t+1),Nat.mul_assoc]

/-- Require all j hits to be inside a prescribed pool of u out of t positions. -/
theorem reserve_pool_block {h q k t j u r m B : Nat} (hq : q = 2^h) (hk : k = q*q)
    (pool : u ≤ t) (hi : t ≤ k+2*q) (room : j*q ≤ u) (many : 4*q ≤ h*j)
    (block : k*2^k ≤ r*m) (goal : 2*r*B ≤ k*2^(2*q)) :
    (B+1)*(2^(t+1)-subChoices u j)^m ≤ (2^(t+1))^m := by
  let a := subChoices u j
  let c := 2^(t+1)-a
  have total : a+c = 2^(t+1) := by
    apply Nat.add_sub_of_le
    have le := bin_le 1 u j
    simp only [binWeight,Nat.one_pow,Nat.mul_one] at le
    exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (Nat.le_trans pool (Nat.le_succ _)))
  have pos : 0 < r := by
    have kp : 0 < k := by rw [hk,hq]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have := Nat.lt_of_lt_of_le (Nat.mul_pos kp (Nat.two_pow_pos _)) block
    exact Nat.pos_of_mul_pos_right this
  have bound : B*(a+c) ≤ m*a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [total,Nat.pow_succ]
    calc
      _ = 2*r*B*2^t := by ac_rfl
      _ ≤ k*2^(2*q)*2^t := Nat.mul_le_mul_right _ goal
      _ ≤ k*2^k*a := reserve_pool_supply hq hi room many
      _ ≤ r*m*a := Nat.mul_le_mul_right _ block
      _ = r*(m*a) := Nat.mul_assoc _ _ _
  have result := reserve_block_bound a c m B (by rw [total]; exact Nat.two_pow_pos _) bound
  rw [total] at result
  exact result

theorem reserve_sparse_block {h q k t j r m B : Nat} (hq : q = 2^h) (hk : k = q*q)
    (lo : k ≤ t) (hi : t ≤ k+2*q) (small : j ≤ q) (many : 4*q ≤ h*j)
    (block : k*2^k ≤ r*m) (goal : 2*r*B ≤ k*2^(2*q)) :
    (B+1)*(2^(t+1)-subChoices t j)^m ≤ (2^(t+1))^m := by
  exact reserve_pool_block hq hk (Nat.le_refl _) hi
    (Nat.le_trans (Nat.mul_le_mul_right _ small) (hk ▸ lo : q*q ≤ t)) many block goal

theorem reserve_collision_rate {t j h q : Nat} (size : q*q ≤ t+1)
    (small : h*(j+1) ≤ 5*q) :
    h^2*((t+1)*subChoices t j ^ 2) ≤ 25*subChoices (t+1) (j+1)^2 := by
  have b := Nat.pow_le_pow_left small 2
  rw [Nat.mul_pow,Nat.mul_pow, Nat.pow_two q,show 5^2 = 25 by decide] at b
  have le := Nat.le_trans b (Nat.mul_le_mul_left _ size)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  rw [Nat.mul_left_comm,reserve_collision_weight,← Nat.mul_assoc,← Nat.mul_assoc,
      Nat.mul_comm (t+1) 25]
  exact Nat.mul_le_mul_right _ le

end RandomKripke
