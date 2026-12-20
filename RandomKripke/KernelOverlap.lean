import RandomKripke.SingletonSizes

/-! Two candidate independent sets of size l, intersection j, difference d.
A row outside their union which has to hit both has outsideWords q h
possibilities, with q = 2^l and h = 2^d. The number of such rows is z.
For the core condition the d rows of the other set are unconstrained in
the single event. For the kernel condition each must hit the first set. -/
namespace RandomKripke

def innerSingle (core : Bool) (q d z : Nat) :=
  (if core then q else q-1)^d * (q-1)^z

def innerJoint (core : Bool) (q h d z : Nat) :=
  (if core then h else h-1)^(d+d) * (outsideWords q h)^z

theorem inner_single_lower (core : Bool) (q d z : Nat) :
    (q-1)^(d+z) ≤ innerSingle core q d z := by
  rw [Nat.pow_add,innerSingle]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by split <;> omega) _)

theorem inner_joint_upper (core : Bool) (q h d z : Nat) :
    innerJoint core q h d z ≤ h^(d+d) * (outsideWords q h)^z := by
  unfold innerJoint
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by split <;> omega) _)

/-- Joint probability divided by the single probability is at most
1/(2^j (2^l-1))^d. Denominators are cleared. -/
theorem inner_joint_near (core : Bool) (l j d z : Nat) (size : j+d = l) :
    (2^j*(2^l-1))^d * innerJoint core (2^l) (2^d) d z ≤
      (2^d)^(l+d+z) * innerSingle core (2^l) d z := by
  have e : outsideWords (2^l) (2^d) ≤ 2^d*(2^l-1) := by
    rw [outsideWords,Nat.mul_comm (2^l),Nat.mul_sub,Nat.mul_one]
    have := Nat.two_pow_pos d
    omega
  have upper := Nat.le_trans (inner_joint_upper core (2^l) (2^d) d z)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e z))
  apply Nat.le_trans (Nat.mul_le_mul_left _ upper)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (inner_single_lower core (2^l) d z))
  have h : (2^j)^d = (2^d)^j := by rw [← Nat.pow_mul,Nat.mul_comm j d,Nat.pow_mul]
  apply Nat.le_of_eq
  rw [Nat.mul_pow,h,Nat.mul_pow,show l+d+z = j+(d+d)+z by omega,
    Nat.pow_add _ (j+(d+d)),Nat.pow_add _ j,Nat.pow_add _ d z]
  ac_rfl

/-- The joint probability is at most 4 * 2^(j*j) times the product.
The hypotheses hold for small intersections in all three windows. -/
theorem inner_joint_far (core : Bool) (l j d z : Nat) (size : j+d = l)
    (room : 4*l+2 ≤ 2^l) (gap : 16*l ≤ 2^d) (count : z ≤ 2*l*2^l) :
    (2^l)^(l+d+z) * innerJoint core (2^l) (2^d) d z ≤
      4*(2^j)^j*(2^d)^(l+d+z)*(innerSingle core (2^l) d z)^2 := by
  let q := 2^l
  let h := 2^d
  let r := q-1
  have rp : 0 < r := by unfold r q; omega
  have small : q^(d+d) ≤ 2*r^(d+d) := by
    have a := power_dilution r 1 (d+d) rp (by unfold r q; omega)
    rwa [show r+1 = q by unfold r q; omega] at a
  have rows := trace_dilute q h (2*l) z (by unfold q; omega) (by unfold h; omega)
    (Nat.two_pow_pos _) count
  have eq : q^(l+d+z) = (2^j)^j*h^j*q^(d+d)*q^z := by
    rw [← Nat.mul_pow,show 2^j*h = q by unfold h q; rw [← Nat.pow_add,size],
      ← Nat.pow_add,← Nat.pow_add]; congr 1; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (inner_joint_upper core (2^l) (2^d) d z))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (inner_single_lower core (2^l) d z) 2))
  calc
    _ = (2^j)^j*h^j*h^(d+d)*(q^(d+d)*(q^z*(outsideWords q h)^z)) := by
      rw [← show q = 2^l from rfl,eq]; unfold h; ac_rfl
    _ ≤ (2^j)^j*h^j*h^(d+d)*(2*r^(d+d)*(2*(h*r^2)^z)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul small rows)
    _ = _ := by
      change _ = 4*(2^j)^j*h^(l+d+z)*(r^(d+z))^2
      rw [show l+d+z = j+(d+d)+z by omega,Nat.pow_add h (j+(d+d)),Nat.pow_add h j,
        Nat.mul_pow h,← Nat.pow_mul r 2 z,Nat.mul_comm 2 z,Nat.pow_mul,
        Nat.pow_add r d d,Nat.pow_add r d z,Nat.pow_two,Nat.pow_two,show 4 = 2*2 by decide]
      ac_rfl

end RandomKripke
