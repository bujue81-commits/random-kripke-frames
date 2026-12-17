import RandomKripke.NoncentralLimit

/-! All sufficiently small images have a centre at once. The size cutoff
may grow with the source. Only the largest admissible size needs testing. -/

namespace RandomKripke

theorem common_shrink {n m k : Nat} {R : Fin n → Fin n → Prop}
    (hn : m ≤ n) (hk : k ≤ m) (h : commonNeighbours R m) :
    commonNeighbours R k := by
  intro l len nd
  obtain ⟨s,hs,ls,mem⟩ := complement_list l nd
  have hd : (l ++ s.take (m-k)).Nodup := by
    refine List.nodup_append.mpr ⟨nd,List.Pairwise.take hs,?_⟩
    rintro x hx _ hy rfl
    exact (mem x).mp (List.mem_of_mem_take hy) hx
  obtain ⟨z,hz⟩ := h _ (by rw [List.length_append,List.length_take,ls,len]; omega) hd
  exact ⟨z,fun x hx => hz x (List.mem_append_left _ hx)⟩

def smallImages (m : Nat) {X : Type} (R : X → X → Prop) :=
  ∀ k, k ≤ m → ∀ S : Fin k → Fin k → Prop, (∃ f, mapsOnto R S f) → hasCentre S

theorem small_images_count (n m : Nat) (hn : m ≤ n) :
    (4^m)^(n-m) * fairFailures (fun _ R => smallImages m R) n ≤
      n^m * ((4^m-1)^(n-m) * 2^(n*n)) := by
  apply Nat.le_trans _ (common_count n m)
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  rintro a h k hk S ⟨f,hf⟩
  exact common_forces_centre (common_shrink hn hk h) hf

theorem fair_small_images (m : Nat) :
    fairLimit (fun _ R => smallImages m R) := by
  intro t ht
  obtain ⟨N,hN⟩ := fair_common_neighbours m t ht
  refine ⟨max m N, ?_⟩
  intro n hn
  apply Nat.lt_of_le_of_lt _ (hN n (by omega))
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  rintro a h k hk S ⟨f,hf⟩
  exact common_forces_centre (common_shrink (by omega : m ≤ n) hk h) hf

/-- A block of d trials, each failing with probability (d-1)/d, has failure
probability at most one half. All inequalities are over naturals. -/
theorem half_block (r : Nat) : 2*r^(r+1) ≤ (r+1)^(r+1) := by
  have h (t : Nat) : (r+t)*r^t ≤ r*(r+1)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        _ = ((r+t)*r^t + r^t)*r := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.succ_mul]
        _ ≤ (r*(r+1)^t + (r+1)^t)*r :=
          Nat.mul_le_mul_right _ (Nat.add_le_add ih (Nat.pow_le_pow_left (Nat.le_succ r) t))
        _ = r*(r+1)^(t+1) := by
          rw [← Nat.succ_mul, Nat.pow_succ]
          ac_rfl
  cases r with
  | zero => decide
  | succ r =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (h (r+1+1))

theorem fair_blocks (d s t : Nat) (hd : 0 < d) (ht : d*s ≤ t) :
    2^s * (d-1)^t ≤ d^t := by
  have base := half_block (d-1)
  rw [Nat.sub_add_cancel hd] at base
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left base s)
    (Nat.pow_le_pow_left (Nat.sub_le d 1) (t-d*s))
  rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le ht] at h
  exact h

def fitsBudget (n m : Nat) :=
  ∃ b : Nat, n ≤ 2^b ∧ m + 4^m * (b*(m+1)) ≤ n

theorem budget_common_rate (n m : Nat) (h : fitsBudget n m) :
    n * fairFailures (fun _ R => commonNeighbours R m) n ≤ 2^(n*n) := by
  obtain ⟨b,hb,hlen⟩ := h
  have hd : 0 < 4^m := Nat.pow_pos (by decide)
  have hp := fair_blocks (4^m) (b*(m+1)) (n-m) hd (by omega)
  rw [Nat.pow_mul] at hp
  have hq := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb (m+1))) hp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 4^m) (n := n-m) hd)
  calc
    _ = n * ((4^m)^(n-m) * fairFailures (fun _ R => commonNeighbours R m) n) := by ac_rfl
    _ ≤ n * (n^m * ((4^m-1)^(n-m) * 2^(n*n))) :=
      Nat.mul_le_mul_left _ (common_count n m)
    _ = n^(m+1) * (4^m-1)^(n-m) * 2^(n*n) := by rw [Nat.pow_succ n m]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hq

theorem last_or_none (P : Nat → Prop) (n : Nat) :
    (∃ m, P m ∧ ∀ k, k ≤ n → P k → k ≤ m) ∨ (∀ k, k ≤ n → ¬ P k) := by
  induction n with
  | zero =>
    by_cases h : P 0
    · exact Or.inl ⟨0,h,fun _ hk _ => hk⟩
    · right
      intro k hk
      rwa [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    by_cases h : P (n+1)
    · exact Or.inl ⟨n+1,h,fun _ hk _ => hk⟩
    have prev (k : Nat) (hk : k ≤ n+1) (hp : P k) : k ≤ n := by
      have ne : k ≠ n+1 := fun e => h (e ▸ hp)
      omega
    rcases ih with ⟨m,hm,hmax⟩ | he
    · exact Or.inl ⟨m,hm,fun k hk hp => hmax k (prev k hk hp) hp⟩
    · exact Or.inr (fun k hk hp => he k (prev k hk hp) hp)

/-- One event quantifies over every admissible order and every target relation. -/
def growingImages : LabelledEvent :=
  fun n R => ∀ k, fitsBudget n k → ∀ S : Fin k → Fin k → Prop,
    (∃ f, mapsOnto R S f) → hasCentre S

def growingCommon : LabelledEvent :=
  fun n R => ∀ k, fitsBudget n k → commonNeighbours R k

theorem growing_common_rate (n : Nat) :
    n * fairFailures growingCommon n ≤ 2^(n*n) := by
  have hn (k : Nat) (h : fitsBudget n k) : k ≤ n := by
    obtain ⟨_,_,hle⟩ := h
    omega
  rcases last_or_none (fitsBudget n) n with ⟨m,hm,hmax⟩ | he
  · apply Nat.le_trans _ (budget_common_rate n m hm)
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    exact fun a ha k hk => common_shrink (hn m hm) (hmax k (hn k hk) hk) ha
  · have zero (l : List (FairWord n)) :
        badCount (fun a => growingCommon n (fairRows n a)) l = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have h : growingCommon n (fairRows n a) :=
          fun k hk => False.elim (he k (hn k hk) hk)
        rw [badCount,ih]
        simp [h]
    rw [fairFailures,zero,Nat.mul_zero]
    exact Nat.zero_le _

theorem fair_growing_common : fairLimit growingCommon := by
  intro t _
  refine ⟨t+1, ?_⟩
  intro n hn
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  rw [Nat.mul_left_comm n t]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t (growing_common_rate n))
    (Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide)))

theorem growing_images_of_common {n : Nat} {R : Fin n → Fin n → Prop}
    (h : growingCommon n R) : growingImages n R := by
  rintro k hk S ⟨f,hf⟩
  exact common_forces_centre (h k hk) hf

theorem growing_images_rate (n : Nat) :
    n * fairFailures growingImages n ≤ 2^(n*n) := by
  apply Nat.le_trans _ (growing_common_rate n)
  exact Nat.mul_le_mul_left _ (bad_count_mono (fun _ h => growing_images_of_common h) _)

theorem fair_growing_images : fairLimit growingImages :=
  fairTypical.mono (P := growingCommon) (Q := growingImages)
    fair_growing_common (fun _ _ h => growing_images_of_common h)

end RandomKripke
