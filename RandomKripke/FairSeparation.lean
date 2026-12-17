import RandomKripke.RepairCompletion

/-! Explicit sample sizes for repaired cycles. This closes the
one-letter separation argument for the fair labelled model. -/

namespace RandomKripke

section Layout
variable {m n a b : Nat}

def packedIndex (i : Fin m) (j : Fin a) : Fin (m*a) :=
  ⟨a*i.val + j.val,by
    have h := Nat.mul_le_mul_left a (show i.val+1 ≤ m from i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm a m] at h
    omega⟩

theorem packed_unique {i u : Fin m} {j v : Fin a}
    (e : packedIndex i j = packedIndex u v) : i = u ∧ j = v := by
  have ha := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have he : a*i.val+j.val = a*u.val+v.val := congrArg Fin.val e
  have eq := congrArg (fun x => x/a) he
  have er := congrArg (fun x => x%a) he
  simp only [Nat.mul_add_div ha,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at eq
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt v.isLt] at er
  exact ⟨Fin.ext eq,Fin.ext er⟩

def poolIndex (i : Slot m a) (x : Fin b) := packedIndex (packedIndex i.1 i.2) x

def packedLayout (room : m*a*b+a ≤ n) : PoolLayout n m a b where
  point := fun i u => ⟨(poolIndex i u).val,by have := (poolIndex i u).isLt; omega⟩
  reserve := fun i => ⟨m*a*b+i.val,by omega⟩
  unique := by
    intro i u j v h
    have he : poolIndex i u = poolIndex j v := Fin.ext (congrArg (Fin.val (n := n)) h)
    obtain ⟨q,r⟩ := packed_unique he
    exact ⟨Prod.ext (packed_unique q).1 (packed_unique q).2, r⟩
  distinct := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : m*a*b+i.val = m*a*b+j.val))
  outside := by
    intro i j v h
    have he : m*a*b+i.val = (poolIndex j v).val := congrArg Fin.val h
    have := (poolIndex j v).isLt
    omega

end Layout

theorem square_le_power (s : Nat) (hs : 4 ≤ s) : s*s ≤ 2^s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction j with
  | zero => decide
  | succ j ih =>
    let k := 4+j
    have hk : 4 ≤ k := by unfold k; omega
    have hh := Nat.mul_le_mul_left k hk
    rw [Nat.mul_comm k 4] at hh
    change k*k ≤ 2^k at ih
    change (k+1)*(k+1) ≤ 2^(k+1)
    rw [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- Each of the ma slots has 2^(H+s) candidates, where a=3ms and
H=3(m-1)s. The whole frame has 2^(H+2s) vertices. -/
theorem repairs_quarter (m : Nat) (hm : 1 ≤ m) (i : Fin m) (s : Nat)
    (hs : 4 ≤ s) (hs₁ : 2*m*(3*m) ≤ s) (hs₂ : 4*(m+1) ≤ s) :
    let n := 2^((m-1)*(3*s)+s+s)
    wordCount n ≤ 4 * eventCount (n := n) (repairEvent m i) := by
  let a := 3*m*s
  let H := (m-1)*(3*s)
  let b := 2^(H+s)
  let n := 2^(H+s+s)
  have hb : 0 < b := Nat.two_pow_pos _
  have ha : 0 < a := Nat.mul_pos (by omega : 0 < 3*m) (by omega : 0 < s)
  have big : 2*(m*a) ≤ 2^s := by
    apply Nat.le_trans _ (square_le_power s hs)
    unfold a
    rw [← Nat.mul_assoc m,← Nat.mul_assoc 2,← Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ hs₁
  have room : m*a*b+a ≤ n := by
    have h₁ : a ≤ m*a := by simpa using Nat.mul_le_mul_right a (by omega : 1 ≤ m)
    have h₂ : m*a ≤ m*a*b := by simpa using Nat.mul_le_mul_left (m*a) (show 1 ≤ b from hb)
    have h₃ := Nat.mul_le_mul_right b big
    rw [Nat.mul_assoc 2,Nat.mul_comm (2^s) b] at h₃
    change _ ≤ 2^(H+s+s)
    rw [Nat.pow_add]
    change _ ≤ b*2^s
    omega
  have overlap : (m-1)*a ≤ m*H := by
    unfold a H
    exact Nat.le_of_eq (by ac_rfl)
  have pools : 2*(m*a)*2^H ≤ b := by
    unfold b
    rw [Nat.pow_add,Nat.mul_comm (2^H)]
    exact Nat.mul_le_mul_right _ big
  have hits : 4*(n*(m+1)) ≤ 2^a := by
    have h₁ : 4*(m+1) ≤ 2^s := Nat.le_trans hs₂ (Nat.le_of_lt Nat.lt_two_pow_self)
    have eq : a = H+s+s+s := by
      unfold a H
      have ht : m-1+1 = m := by omega
      have he := congrArg (fun x => x*(3*s)) ht
      change (m-1+1)*(3*s) = m*(3*s) at he
      rw [Nat.add_mul,Nat.one_mul, Nat.mul_left_comm m 3] at he
      rw [Nat.mul_assoc]
      omega
    rw [eq,Nat.pow_add,Nat.mul_left_comm 4]
    exact Nat.mul_le_mul_left n h₁
  exact repair_density (packedLayout room) i ha ⟨0,hb⟩ H overlap pools hits

theorem repairs_frequent (m : Nat) (hm : 1 ≤ m) (i : Fin m) : repairFrequently m i := by
  intro N
  let s := N + 4 + 2*m*(3*m) + 4*(m+1)
  refine ⟨2^((m-1)*(3*s)+s+s),?_,repairs_quarter m hm i s
    (by unfold s; omega) (by unfold s; omega) (by unfold s; omega)⟩
  apply Nat.le_trans _ (Nat.le_of_lt Nat.lt_two_pow_self)
  unfold s
  omega

theorem fair_relative_separation {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  gap_from_frequent_repairs ext (fun m hm => repairs_frequent m (by omega)) useU Γ hs

theorem explicit_fair_separation (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid bitFrame b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  fair_relative_separation bit_frame_extensions useU Γ hs

/-- The basic fragment excludes the universal modality. -/
def inFragment (useU : Bool) : Formula → Prop
  | .atom _ => True
  | .neg a | .dia a => inFragment useU a
  | .conj a b => inFragment useU a ∧ inFragment useU b
  | .globalBox a => useU = true ∧ inFragment useU a

theorem one_letter_in_fragment {useU : Bool} {a : Formula} :
    usesOnlyZero useU a → inFragment useU a := by
  induction a with
  | atom _ => exact fun _ => trivial
  | neg _ ih | dia _ ih => exact ih
  | conj _ _ ih jh => exact fun h => ⟨ih h.1,jh h.2⟩
  | globalBox _ ih => exact fun h => ⟨h.1,ih h.2⟩

/-- Even in the basic case we allow all base validities and all rules of
the larger language. Only the additional generators and goals are restricted. -/
def finiteNormalBasis (B : Nat → Nat → Prop) (useU : Bool) : Prop :=
  ∃ Γ : List Formula,
    (∀ a ∈ Γ, inFragment useU a ∧ fairLimit (fun _ R => valid R a)) ∧
    ∀ a, inFragment useU a → fairLimit (fun _ R => valid R a) →
      Derives (fun b => valid B b ∨ b ∈ Γ) a

theorem extension_no_finite_basis {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (useU : Bool) : ¬ finiteNormalBasis B useU := by
  rintro ⟨Γ,hs,hall⟩
  obtain ⟨m,_,hl,hf,hnd⟩ := fair_relative_separation ext useU Γ (fun a h => (hs a h).2)
  exact hnd (hall _ (one_letter_in_fragment hl) hf)

theorem no_finite_normal_basis (useU : Bool) : ¬ finiteNormalBasis bitFrame useU :=
  extension_no_finite_basis bit_frame_extensions useU

end RandomKripke
