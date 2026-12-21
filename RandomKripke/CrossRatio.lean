import RandomKripke.CrossScale

/-! Count B by its overlap z with A and its y new points. For small
overlap one binomial mass survives the comparison and sums over y.
For large overlap an exterior hit of A alone suffices. -/
namespace RandomKripke
variable {n a b c x y z D X W : Nat}

theorem cross_small_ratio (s : CrossScale n a D)
    (ax : z+x = a) (by' : z+y = b) (sz : a+y+c = n)
    (zp : 0 < z) (xy : x ≤ y) (small : z ≤ x)
    (count : 2^(a*b+y*a+z*x) * (2^a*2^b)^c * X ≤
      (hitWords a*hitWords b+2^z)^c * W) :
    crossFactor D a * (2^a)^n * subChoices n a * subChoices a z * subChoices n y * X ≤
      W * binWeight (hitWords a) n y := by
  have l := s.large
  have big := cross_dilute (c := c) s (b := b) (by omega) (z := z) (by omega) (by omega)
  have ct := Nat.le_trans count (Nat.mul_le_mul_right _ big)
  have pa := (cross_hit_room l).2.2
  have pb : (2^b)^y ≤ 2*(hitWords b)^y := by
    obtain ⟨h,_,_⟩ := cross_hit_room (a := b) (by omega)
    have h' := power_dilution (hitWords b) 1 y (by omega) (by omega)
    rwa [show hitWords b + 1 = 2^b from Nat.sub_add_cancel (Nat.two_pow_pos _)] at h'
  have h := Nat.mul_le_mul_right (crossFactor D a * subChoices n a * subChoices a z * subChoices n y)
    (Nat.mul_le_mul (Nat.mul_le_mul ct pa) pb)
  have bin := bin_le (hitWords b) n a
  rw [show hitWords b+1 = 2^b from Nat.sub_add_cancel (Nat.two_pow_pos _)] at bin
  have f := Nat.mul_le_mul_right (W*binWeight (hitWords a) n y)
    (Nat.mul_le_mul (cross_small_gain s zp small ax) bin)
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.two_pow_pos (z*x)) (Nat.pow_pos (n := n) (Nat.two_pow_pos b)))
  apply Nat.le_trans _ (Nat.le_trans h (Nat.le_trans _ f))
  · rw [Nat.pow_add 2 (a*b+y*a),Nat.pow_add 2 (a*b),Nat.mul_comm a b,
      Nat.mul_comm y a,Nat.pow_mul 2 b a,Nat.pow_mul 2 a y,Nat.mul_pow,
      show (2^a)^n = (2^a)^a * (2^a)^y * (2^a)^c by
        rw [← Nat.pow_add,← Nat.pow_add,sz],
      show (2^b)^n = (2^b)^a * (2^b)^y * (2^b)^c by
        rw [← Nat.pow_add,← Nat.pow_add,sz]]
    exact Nat.le_of_eq (by ac_rfl)
  unfold binWeight
  rw [show n-y = a+c by omega,show n-a = y+c by omega,
    Nat.pow_add,Nat.pow_add,Nat.mul_pow,show 8 = 2*2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem cross_large_ratio (s : CrossScale n a D)
    (ax : z+x = a) (by' : z+y = b) (sz : a+y+c = n)
    (yp : 0 < y) (xy : x ≤ y) (big : x ≤ z)
    (count : 2^(a*b+y*a+z*x) * (2^a)^c * X ≤ (hitWords a)^c * W) :
    crossFactor D a * (y*(y+1)) * subChoices n a * subChoices a z * subChoices n y * X ≤ W := by
  have l := s.large
  have cost : a*a + (a+z)*y ≤ a*b+y*a+z*x := by
    have h := Nat.mul_le_mul_left x xy
    rw [← by',Nat.mul_add,Nat.add_mul,Nat.mul_comm y a]
    have eq : a*a = a*z + z*x + x*x := by
      rw [Nat.add_assoc,← Nat.add_mul,ax,← Nat.mul_add,ax]
    have eq' : a*y = z*y+x*y := by rw [← Nat.add_mul,ax]
    omega
  have ct := Nat.le_trans (Nat.mul_le_mul_right X
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cost))) count
  have pa : (2^a)^y ≤ (2*hitWords a)^y := by
    have := (cross_hit_room l).1
    apply Nat.pow_le_pow_left
    unfold hitWords at *
    omega
  have h := Nat.mul_le_mul_right
    (crossFactor D a * (y*(y+1)) * subChoices n a * subChoices a z * subChoices n y)
    (Nat.mul_le_mul ct pa)
  have bin := bin_le (hitWords a) n a
  rw [show hitWords a+1 = 2^a from Nat.sub_add_cancel (Nat.two_pow_pos _)] at bin
  have f := Nat.mul_le_mul_right W (Nat.mul_le_mul (cross_large_gain s yp xy big ax) bin)
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.two_pow_pos ((a+z)*y)) (Nat.pow_pos (n := n) (Nat.two_pow_pos a)))
  apply Nat.le_trans _ (Nat.le_trans h (Nat.le_trans _ f))
  · rw [Nat.pow_add 2 (a*a),Nat.pow_mul 2 a a,
      show (2^a)^n = (2^a)^a * (2^a)^y * (2^a)^c by rw [← Nat.pow_add,← Nat.pow_add,sz]]
    exact Nat.le_of_eq (by ac_rfl)
  unfold binWeight
  rw [show n-a = y+c by omega,Nat.pow_add,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

end RandomKripke
