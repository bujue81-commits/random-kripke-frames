import RandomKripke.SingletonOverlap

/-! Relative counts for two placements. Near coincidences are compared
with one success, far pairs with the product of two success counts. -/
namespace RandomKripke

def traceJoint {n : Nat} (a b : TracePlacement n) (w : FairWord n) :=
  traceSuccess a w ∧ traceSuccess b w

theorem trace_scale (n k : Nat) (kn : k ≤ n) :
    (2^k)^n * transitionWords n k k = (2^k-1)^(n-k)*wordCount n := by
  rw [transitionWords,← weight_rescale n k kn]
  ac_rfl

theorem joint_ratio {n k j d t : Nat} {a b : TracePlacement n}
    (ha : a ∈ tracePlacements n k) (hb : b ∈ tracePlacements n k)
    (hd : (traceDiff b.1 a.1).length = d) (hk : j+d = k) (hn : k+d+t = n) :
    (2^d)^j * (2^k-1)^d * ((2^d)*(2^k-1))^t * eventCount (traceJoint a b) ≤
      (outsideWords (2^k) (2^d))^t * transitionWords n k k := by
  have H := joint_bound a b ha hb
  dsimp only at H
  rw [hd,show n-(k+d) = t by omega,Nat.mul_pow] at H
  have E := trace_scale n k (by omega)
  rw [show n-k = d+t by omega,Nat.pow_add] at E
  let q := 2^k
  let h := 2^d
  let r := q-1
  let C := outsideWords q h
  let Y := transitionWords n k k
  let X := eventCount (traceJoint a b)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n := n) (Nat.two_pow_pos k))
    (Nat.pow_pos (n := d+d) (Nat.two_pow_pos d)))
  calc
    _ = q^n * h^n * X * (r^d*r^t) := by
      rw [show h^n = h^(d+d)*h^j*h^t by rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega,
        Nat.mul_pow]
      unfold h r q X
      ac_rfl
    _ ≤ h^(d+d) * C^t * wordCount n * (r^d*r^t) := Nat.mul_le_mul_right _ H
    _ = h^(d+d) * C^t * (q^n * Y) := by
      unfold q Y
      rw [E]
      unfold r q
      ac_rfl
    _ = _ := by unfold C q h Y; ac_rfl

theorem joint_near {n k j d t : Nat} {a b : TracePlacement n}
    (ha : a ∈ tracePlacements n k) (hb : b ∈ tracePlacements n k)
    (hd : (traceDiff b.1 a.1).length = d) (hk : j+d = k) (hn : k+d+t = n)
    (hp : 1 < 2^k) :
    (2^j*(2^k-1))^d * eventCount (traceJoint a b) ≤ transitionWords n k k := by
  have h := joint_ratio ha hb hd hk hn
  have e : outsideWords (2^k) (2^d) ≤ 2^d*(2^k-1) := by
    rw [outsideWords,Nat.mul_comm (2^k),Nat.mul_sub,Nat.mul_one]
    have := Nat.two_pow_pos d
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t)
    (Nat.mul_pos (Nat.two_pow_pos d) (show 0 < 2^k-1 by omega)))
  rw [Nat.mul_pow (2^j),← Nat.pow_mul,Nat.mul_comm j d,Nat.pow_mul]
  apply Nat.le_trans _ (Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e t)))
  exact Nat.le_of_eq (by ac_rfl)

theorem trace_dilute (q h k t : Nat) (hq : 2 ≤ q) (hh : 8*k ≤ h) (hpos : 0 < h)
    (ht : t ≤ k*q) :
    q^t * (outsideWords q h)^t ≤ 2*(h*(q-1)^2)^t := by
  let r := q-1
  have hr : 0 < r := by unfold r; omega
  have hrq : q ≤ 2*r := by unfold r; omega
  have e : q*outsideWords q h ≤ h*r^2+q := by
    have h₁ := Nat.mul_le_mul_right h hq
    have h₂ : outsideWords q h + 2*h = q*h+1 := by unfold outsideWords; omega
    have h₃ := congrArg (q * ·) h₂
    have h₄ : q = r+1 := by unfold r; omega
    rw [h₄] at h₃ ⊢
    grind
  rw [← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left e _)
  apply power_dilution _ _ _ (Nat.mul_pos hpos (Nat.pow_pos hr))
  calc
    _ ≤ 2*(k*(2*r))*(2*r) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_trans ht (Nat.mul_le_mul_left k hrq))) hrq
    _ = 8*k*r^2 := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ hh

theorem joint_far {n k j d t : Nat} {a b : TracePlacement n}
    (ha : a ∈ tracePlacements n k) (hb : b ∈ tracePlacements n k)
    (hd : (traceDiff b.1 a.1).length = d) (hk : j+d = k) (hn : k+d+t = n)
    (scale : n = k*2^k) (hp : 4*k+2 ≤ 2^k) (hh : 8*k ≤ 2^d) :
    wordCount n * eventCount (traceJoint a b) ≤
      4*(2^j)^j*(transitionWords n k k)^2 := by
  let q := 2^k
  let h := 2^d
  let r := q-1
  let C := outsideWords q h
  let Y := transitionWords n k k
  let X := eventCount (traceJoint a b)
  have rp : 0 < r := by unfold r q; omega
  have hq : q^(d+d) ≤ 2*r^(d+d) := by
    have e := power_dilution r 1 (d+d) rp (by unfold r q; omega)
    rwa [show r+1 = q by unfold r q; omega] at e
  have ho := trace_dilute q h k t (by unfold q; omega) hh (Nat.two_pow_pos d) (by unfold q; omega)
  have bnd : q^n * X ≤ 4*(2^j)^j*r^(n-k)*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n := d) rp)
      (Nat.pow_pos (n := t) (Nat.mul_pos (Nat.two_pow_pos d) rp)))
    calc
      _ = (2^j)^j*q^(d+d)*q^t * (h^j*r^d*(h*r)^t*X) := by
        have e : q^n = ((2^j)^j*h^j)*q^(d+d)*q^t := by
          rw [← Nat.mul_pow,show 2^j*h = q by unfold h q; rw [← Nat.pow_add,hk],
            ← Nat.pow_add,← Nat.pow_add]; congr 1; omega
        rw [e]; unfold h; ac_rfl
      _ ≤ (2^j)^j*q^(d+d)*q^t * (C^t*Y) :=
        Nat.mul_le_mul_left _ (joint_ratio ha hb hd hk hn)
      _ = (2^j)^j*Y*(q^(d+d)*(q^t*C^t)) := by ac_rfl
      _ ≤ (2^j)^j*Y*(2*r^(d+d)*(2*(h*r^2)^t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hq ho)
      _ = _ := by
        rw [show n-k = d+t by omega,Nat.pow_add,Nat.pow_add,Nat.mul_pow,Nat.mul_pow,
          Nat.pow_two r,Nat.mul_pow,show 4 = 2*2 by decide]
        unfold h
        ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) (Nat.two_pow_pos k))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ bnd)
  have e := trace_scale n k (by omega)
  change q^n * Y = r^(n-k)*wordCount n at e
  exact Nat.le_of_eq (by
    rw [Nat.pow_two,← Nat.mul_assoc,show wordCount n*(4*(2^j)^j*r^(n-k)) =
      4*(2^j)^j*(r^(n-k)*wordCount n) by ac_rfl,e.symm]
    unfold Y q
    ac_rfl)

end RandomKripke
