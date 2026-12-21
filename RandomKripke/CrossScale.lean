import RandomKripke.CrossCount

/-! Integer margins for the overlap estimates. The multiplier includes
the cost of summing over the smaller size a and the overlap z. -/
namespace RandomKripke

def crossFactor (D a : Nat) := D * (a*(a+1)) * (a+1)

structure CrossScale (n a D : Nat) : Prop where
  large : 1280 ≤ a
  precision : D ≤ a
  upper : n ≤ 2^(a+a/4)

variable {n a b c x y z D : Nat}

theorem cross_scale (hn : 2^(2^(40+D)) ≤ n) (ha : fanWidth 1 n ≤ a+1) :
    CrossScale n a D := by
  have lo := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn))).mpr hn
  have ht := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo))).mpr lo
  let t := n.log2.log2
  have hs := Nat.le_trans (square_le_power t (by unfold t; omega))
    ((Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo))).mp (Nat.le_refl _))
  have hp := Nat.mul_le_mul_right t (show 40 ≤ t by unfold t; omega)
  unfold fanWidth at ha
  unfold t at hs hp
  refine ⟨by omega,by omega,Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) ?_⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cross_margin (s : CrossScale n a D) : 8*crossFactor D a*a ≤ 2^(a/4) := by
  have large := s.large
  let j := a/32
  have hj : 40 ≤ j := by unfold j; omega
  have h : a+1 ≤ 2^j := by
    have := Nat.mul_le_mul_right j hj
    apply Nat.le_trans _ (square_le_power j (by omega))
    unfold j at *
    omega
  have d := Nat.le_trans (Nat.le_succ a) h
  have prod := Nat.mul_le_mul
    (Nat.mul_le_mul (show 8 ≤ 2^j by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans s.precision d) (Nat.mul_le_mul d h)) h)) d
  apply Nat.le_trans prod
  simp only [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold j
  omega

theorem cross_hit_room (big : 1280 ≤ a) :
    2*a ≤ hitWords a ∧ 2^(a-1) ≤ hitWords a ∧
    (2^a)^a ≤ 2*(hitWords a)^a := by
  have sq := square_le_power a (by omega)
  have mul := Nat.mul_le_mul_right a big
  have e : 2^(a-1)*2 = 2^a := by rw [← Nat.pow_succ,show (a-1).succ = a by omega]
  have room : 2*a ≤ hitWords a := by unfold hitWords; omega
  have h := power_dilution (hitWords a) 1 a (by omega) (by omega)
  rw [show hitWords a + 1 = 2^a from Nat.sub_add_cancel (Nat.two_pow_pos _)] at h
  exact ⟨room,by unfold hitWords; omega,h⟩

theorem cross_dilute (s : CrossScale n a D) (ab : a ≤ b) (small : z+z ≤ a)
    (cn : c ≤ n) :
    (hitWords a*hitWords b+2^z)^c ≤ 2*(hitWords a*hitWords b)^c := by
  have l := s.large
  obtain ⟨p,q,_⟩ := cross_hit_room l
  obtain ⟨r,t,_⟩ := cross_hit_room (a := b) (by omega)
  apply power_dilution _ _ _ (Nat.mul_pos (by omega) (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans cn s.upper)))
  apply Nat.le_trans _ (Nat.mul_le_mul q t)
  rw [show 2 * 2^(a+a/4) = 2^(a+a/4+1) by rw [Nat.pow_succ,Nat.mul_comm],
    ← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cross_small_gain (s : CrossScale n a D) (zp : 0 < z) (small : z ≤ x)
    (ax : z+x = a) :
    8 * crossFactor D a * subChoices a z ≤ 2^(z*x) := by
  have e := Nat.le_trans (cross_margin s) (Nat.pow_le_pow_right (by decide) (show a/4 ≤ x by omega))
  have p := Nat.pow_le_pow_left e z
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm x z] at p
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_self_pow (by omega : z ≠ 0) _) (choices_upper _ _)) p

theorem cross_large_gain (s : CrossScale n a D) (yp : 0 < y) (xy : x ≤ y)
    (big : x ≤ z) (ax : z+x = a) :
    crossFactor D a * (y*(y+1)) * subChoices a z * subChoices n y * 2^y ≤ 2^((a+z)*y) := by
  have base : 8*crossFactor D a*a*n ≤ 2^(a+z) := by
    apply Nat.le_trans (Nat.mul_le_mul (cross_margin s) s.upper)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.pow_le_pow_left base y
  have h := Nat.lt_two_pow_self (n := y)
  have small : y*(y+1) ≤ 2^y * 2^y := Nat.mul_le_mul (by omega) h
  have l := s.large
  have g := Nat.le_trans (choices_back a z x ax) (Nat.pow_le_pow_right (by omega) xy)
  have q := Nat.mul_le_mul_right (2^y)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow (by omega : y ≠ 0) (crossFactor D a)) small) g) (choices_upper n y))
  rw [← Nat.pow_mul] at p
  apply Nat.le_trans q
  apply Nat.le_trans _ p
  rw [show 8 = 2*2*2 by decide]
  simp only [Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

end RandomKripke
