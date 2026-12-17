import Std

/-! Weighted binary trials. False has weight a and true has weight b.
A list of demands may share arbitrarily many coordinates. Within one
two-coordinate demand the coordinates must be different. -/

namespace RandomKripke
abbrev BitStream := Nat → Bool

def pushBit (v : Bool) (x : BitStream) : BitStream
  | 0 => v
  | i+1 => x i

def cubeWeight (a b : Nat) : Nat → (BitStream → Nat) → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => a * cubeWeight a b n (fun x => f (pushBit false x)) +
               b * cubeWeight a b n (fun x => f (pushBit true x))

def increasingBits (f : BitStream → Nat) :=
  ∀ x y, (∀ i, x i = true → y i = true) → f x ≤ f y

theorem increase_tail {f : BitStream → Nat} (hf : increasingBits f) (v : Bool) :
    increasingBits (fun x => f (pushBit v x)) := by
  intro x y h
  apply hf
  intro i
  cases i with
  | zero => exact fun e => e
  | succ j => exact h j

theorem weighted_pair (a b x y u v : Nat) (hx : x ≤ y) (hu : u ≤ v) :
    (a*x+b*y)*(a*u+b*v) ≤ (a+b)*(a*(x*u)+b*(y*v)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  apply Nat.le_trans (Nat.le_add_right _ (a*b*s*t))
  apply Nat.le_of_eq
  simp only [Nat.mul_add,Nat.add_mul]
  ac_rfl

section Cube
variable (a b : Nat)

theorem cube_constant (n k : Nat) :
    cubeWeight a b n (fun _ => k) = (a+b)^n*k := by
  induction n with
  | zero => simp [cubeWeight]
  | succ n ih =>
    rw [cubeWeight,ih,Nat.pow_succ,← Nat.add_mul]
    ac_rfl

theorem cube_mono (n : Nat) {f g : BitStream → Nat} (h : ∀ x, f x ≤ g x) :
    cubeWeight a b n f ≤ cubeWeight a b n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [cubeWeight,cubeWeight]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun x => h (pushBit false x))))
      (Nat.mul_le_mul_left _ (ih (fun x => h (pushBit true x))))

theorem cube_first_bit (n : Nat) {f : BitStream → Nat} (hf : increasingBits f) :
    cubeWeight a b n (fun x => f (pushBit false x)) ≤
    cubeWeight a b n (fun x => f (pushBit true x)) := by
  apply cube_mono
  intro x
  apply hf
  intro i
  cases i <;> simp [pushBit]

theorem cube_association (n : Nat) {f g : BitStream → Nat}
    (hf : increasingBits f) (hg : increasingBits g) :
    cubeWeight a b n f * cubeWeight a b n g ≤
      (a+b)^n * cubeWeight a b n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => simp [cubeWeight]
  | succ n ih =>
    rw [cubeWeight,cubeWeight,cubeWeight]
    apply Nat.le_trans (weighted_pair a b _ _ _ _
      (cube_first_bit a b n hf) (cube_first_bit a b n hg))
    have h := Nat.add_le_add
      (Nat.mul_le_mul_left a (ih (increase_tail hf false) (increase_tail hg false)))
      (Nat.mul_le_mul_left b (ih (increase_tail hf true) (increase_tail hg true)))
    apply Nat.le_trans (Nat.mul_le_mul_left (a+b) h)
    rw [Nat.pow_succ, Nat.mul_left_comm a ((a+b)^n), Nat.mul_left_comm b ((a+b)^n),
      ← Nat.mul_add]
    exact Nat.le_of_eq (by ac_rfl)

def oneBit (i : Nat) (x : BitStream) := if x i then 1 else 0

def eitherBit (i j : Nat) (x : BitStream) := if x i || x j then 1 else 0

theorem one_bit_weight {n i : Nat} (hi : i < n) :
    (a+b)*cubeWeight a b n (oneBit i) = b*(a+b)^n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [cubeWeight]
      simp only [oneBit,pushBit,Bool.false_eq_true,↓reduceIte,cube_constant,
        Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ]
      ac_rfl
    | succ i =>
      rw [cubeWeight]
      change (a+b)*(a*cubeWeight a b n (oneBit i) + b*cubeWeight a b n (oneBit i)) = _
      rw [← Nat.add_mul,ih (by omega),Nat.pow_succ]
      ac_rfl

theorem either_bit_weight {n i j : Nat} (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    (a+b)^2*cubeWeight a b n (eitherBit i j) = b*(a+a+b)*(a+b)^n := by
  have first (l k : Nat) (hk : k < l) :
      (a+b)^2*cubeWeight a b (l+1) (eitherBit 0 (k+1)) = b*(a+a+b)*(a+b)^(l+1) := by
    rw [cubeWeight]
    have e : (fun x => eitherBit 0 (k+1) (pushBit true x)) = fun _ => 1 := by
      funext x
      simp [eitherBit,pushBit]
    have f : (fun x => eitherBit 0 (k+1) (pushBit false x)) = oneBit k := by
      funext x
      simp [eitherBit,pushBit,oneBit]
    rw [e,f,cube_constant,Nat.mul_one,Nat.pow_two,Nat.mul_assoc (a+b) (a+b),
      Nat.mul_add (a+b) (a * _),Nat.mul_left_comm (a+b) a,one_bit_weight a b hk,
      Nat.pow_succ (a+b) l]
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i <;> cases j
    · omega
    · rename_i j
      exact first n j (by omega)
    · rename_i i
      have e : eitherBit (i+1) 0 = eitherBit 0 (i+1) := by
        funext x
        simp [eitherBit,Bool.or_comm]
      rw [e]
      exact first n i (by omega)
    · rename_i i j
      rw [cubeWeight]
      change (a+b)^2*(a*cubeWeight a b n (eitherBit i j) +
        b*cubeWeight a b n (eitherBit i j)) = _
      rw [← Nat.add_mul,Nat.mul_left_comm,ih (by omega) (by omega) (by omega),Nat.pow_succ (a+b) n]
      ac_rfl

theorem cube_product_lower {n : Nat} (hp : 0 < a+b)
    {f g : BitStream → Nat} (hf : increasingBits f) (hg : increasingBits g)
    {p q s t : Nat} (h : (a+b)^n*p ≤ s*cubeWeight a b n f)
    (k : (a+b)^n*q ≤ t*cubeWeight a b n g) :
    (a+b)^n*(p*q) ≤ s*t*cubeWeight a b n (fun x => f x * g x) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) hp)
  calc
    _ = ((a+b)^n*p)*((a+b)^n*q) := by ac_rfl
    _ ≤ (s*cubeWeight a b n f)*(t*cubeWeight a b n g) := Nat.mul_le_mul h k
    _ = s*t*(cubeWeight a b n f*cubeWeight a b n g) := by ac_rfl
    _ ≤ s*t*((a+b)^n*cubeWeight a b n (fun x => f x * g x)) :=
      Nat.mul_le_mul_left _ (cube_association a b n hf hg)
    _ = _ := by ac_rfl

end Cube

inductive Anchor (n : Nat) where
  | single (i : Fin n)
  | double (i j : Fin n) (distinct : i ≠ j)

variable {n : Nat}

def anchorTest : Anchor n → BitStream → Nat
  | .single i => oneBit i.val
  | .double i j _ => eitherBit i.val j.val

def extraBits : Anchor n → Nat
  | .single _ => 0
  | .double _ _ _ => 1

def jointTest : List (Anchor n) → BitStream → Nat
  | [], _ => 1
  | t :: l, x => anchorTest t x * jointTest l x

def doubled : List (Anchor n) → Nat
  | [] => 0
  | t :: l => extraBits t + doubled l

theorem anchor_increasing (t : Anchor n) : increasingBits (anchorTest t) := by
  intro x y h
  cases t with
  | single i =>
    by_cases e : x i.val = true
    · simp [anchorTest,oneBit,e,h _ e]
    · simp [anchorTest,oneBit,e]
  | double i j _ =>
    by_cases e : (x i.val || x j.val) = true
    · have ey := Bool.or_eq_true _ _ |>.mpr ((Bool.or_eq_true _ _).mp e |>.imp (h _) (h _))
      simp only [anchorTest,eitherBit,e,ey,Nat.le_refl]
    · unfold anchorTest eitherBit
      simp [e]

theorem joint_increasing (l : List (Anchor n)) : increasingBits (jointTest l) := by
  induction l with
  | nil => exact fun _ _ _ => Nat.le_refl _
  | cons t l ih =>
    exact fun x y h => Nat.mul_le_mul (anchor_increasing t x y h) (ih x y h)

theorem anchor_weight (a b : Nat) (t : Anchor n) :
    (a+b)^n * (b*(a+a+b)^extraBits t) =
      (a+b)^(1+extraBits t) * cubeWeight a b n (anchorTest t) := by
  cases t with
  | single i =>
    simp only [anchorTest,extraBits,Nat.pow_zero,Nat.mul_one,Nat.pow_one,Nat.add_zero]
    rw [one_bit_weight a b i.isLt,Nat.mul_comm]
  | double i j ne =>
    simp only [anchorTest,extraBits,Nat.pow_one]
    rw [either_bit_weight a b i.isLt j.isLt (fun h => ne (Fin.ext h)),Nat.mul_comm]

/-- For p=b/(a+b), the normalized weight of passing every requirement is
at least p^length times (2-p)^doubled. No disjointness between tests. -/
theorem anchor_lower_bound (a b : Nat) (hp : 0 < a+b) (l : List (Anchor n)) :
    (a+b)^n * (b^l.length * (a+a+b)^doubled l) ≤
      (a+b)^(l.length+doubled l) * cubeWeight a b n (jointTest l) := by
  induction l with
  | nil => simp [jointTest,doubled,cube_constant]
  | cons t l ih =>
    have h := cube_product_lower a b hp (anchor_increasing t) (joint_increasing l)
      (Nat.le_of_eq (anchor_weight a b t)) ih
    rw [List.length_cons,doubled,Nat.pow_succ b, Nat.pow_add (a+a+b),
      show l.length+1+(extraBits t+doubled l) = 1+extraBits t+(l.length+doubled l) by omega,
      Nat.pow_add (a+b)]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

end RandomKripke
