import RandomKripke.CycleSeparator

/-! Fair two-step reachability for the exact bit encoding in CycleSeparator.
The proof works with integer counts throughout. Each new intermediate point
uses two fresh coordinates. Flipping either bit permutes the whole sample. -/

namespace RandomKripke

section Counts

variable {α : Type} (P Q : α → Prop)

theorem bad_count_perm {l r : List α} (h : l.Perm r) :
    badCount P l = badCount P r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [badCount, ih]
  | swap x y l => simp only [badCount]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem bad_count_map (f : α → α) (l : List α) :
    badCount P (l.map f) = badCount (fun a => P (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, badCount, ih]

theorem bad_count_split (l : List α) :
    badCount (fun a => P a ∨ Q a) l + badCount (fun a => P a ∨ ¬Q a) l =
      badCount P l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [badCount, badCount, badCount]
    split <;> split <;> split <;> grind

/-- Every involution permutes the list of all words. -/
theorem involution_perm_range {N : Nat} (f : Fin N → Fin N)
    (h : ∀ a, f (f a) = a) :
    ((List.finRange N).map f).Perm (List.finRange N) := by
  have nd : ((List.finRange N).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange N)
    intro i j hij he
    apply hij
    rw [← h i, ← h j, he]
  rw [List.perm_ext_iff_of_nodup nd (List.nodup_finRange N)]
  intro a
  exact ⟨fun _ => List.mem_finRange _, fun _ =>
    List.mem_map.mpr ⟨f a,List.mem_finRange _,h a⟩⟩

/-- If an involution preserves a condition and reverses a test, each
test outcome accounts for exactly half the failures of the condition. -/
theorem fair_half {N : Nat} (p t : Fin N → Prop) (f : Fin N → Fin N)
    (inv : ∀ a, f (f a) = a)
    (keep : ∀ a, p (f a) ↔ p a) (flip : ∀ a, t (f a) ↔ ¬ t a) :
    2 * badCount (fun a => p a ∨ t a) (List.finRange N) =
      badCount p (List.finRange N) := by
  have he := bad_count_perm (fun a => p a ∨ t a) (involution_perm_range f inv)
  rw [bad_count_map] at he
  simp only [keep, flip] at he
  have h := bad_count_split p t (List.finRange N)
  omega

theorem bad_count_universal {β : Type} (f : β → α → Prop) (l : List α)
    (s : List β) (d b : Nat) (h : ∀ i, d * badCount (f i) l ≤ b) :
    d * badCount (fun a => ∀ i ∈ s, f i a) l ≤ s.length * b := by
  induction s with
  | nil =>
    have he : badCount (fun _ : α => True) l = 0 := by
      clear h
      induction l with
      | nil => rfl
      | cons a l ih => simp [badCount, ih]
    simp [he]
  | cons i s ih =>
    simp only [List.forall_mem_cons, List.length_cons, Nat.succ_mul]
    have hu := Nat.mul_le_mul_left d
      (bad_count_union (f i) (fun a => ∀ j ∈ s, f j a) l)
    rw [Nat.mul_add] at hu
    have hi := h i
    omega

end Counts

abbrev FairWord (n : Nat) := Fin (2^(n*n))

section Flip
variable {n : Nat}

def edgeIndex (x y : Fin n) : Nat := x.val*n + y.val

theorem edge_index_lt (x y : Fin n) : edgeIndex x y < n*n := by
  have h := Nat.mul_le_mul_right n x.isLt
  change (x.val+1)*n ≤ n*n at h
  rw [Nat.succ_mul] at h
  unfold edgeIndex
  omega

theorem edge_index_inj (x y u v : Fin n) (h : edgeIndex x y = edgeIndex u v) :
    x = u ∧ y = v := by
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  unfold edgeIndex at h
  rw [Nat.mul_comm x.val, Nat.mul_comm u.val] at h
  have hd := congrArg (fun z => z/n) h
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt y.isLt, Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at hd
  have hm := congrArg (fun z => z%n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt v.isLt] at hm
  exact ⟨Fin.ext hd, Fin.ext hm⟩

def flipEdge (x y : Fin n) (a : FairWord n) : FairWord n :=
  ⟨a.val ^^^ 2^(edgeIndex x y), Nat.xor_lt_two_pow a.isLt
    (Nat.pow_lt_pow_right (by decide) (edge_index_lt x y))⟩

theorem flip_edge_twice (x y : Fin n) (a : FairWord n) :
    flipEdge x y (flipEdge x y a) = a := by
  apply Fin.ext
  simp [flipEdge, Nat.xor_assoc]

theorem flip_edge_self (x y : Fin n) (a : FairWord n) :
    fairRows n (flipEdge x y a) x y ↔ ¬ fairRows n a x y := by
  simp [fairRows, flipEdge, edgeIndex, Nat.testBit_xor]

theorem flip_edge_other {x y u v : Fin n} (a : FairWord n)
    (h : x ≠ u ∨ y ≠ v) :
    fairRows n (flipEdge x y a) u v ↔ fairRows n a u v := by
  have ne : edgeIndex x y ≠ edgeIndex u v := by
    intro he
    obtain ⟨rfl,rfl⟩ := edge_index_inj x y u v he
    simp at h
  unfold edgeIndex at ne
  simp [fairRows, flipEdge, edgeIndex, Nat.testBit_xor, ne]

end Flip

section Paths
variable {n : Nat} (x y : Fin n)

/-- At least one two-step route with the middle vertex in the given list. -/
def viaList (s : List (Fin n)) (a : FairWord n) :=
  ∃ z ∈ s, fairRows n a x z ∧ fairRows n a z y

theorem via_unchanged {u v : Fin n} {s : List (Fin n)}
    (h : ∀ z ∈ s, (u ≠ x ∨ v ≠ z) ∧ (u ≠ z ∨ v ≠ y)) (a : FairWord n) :
    viaList x y s (flipEdge u v a) ↔ viaList x y s a := by
  unfold viaList
  apply exists_congr
  intro z
  by_cases hz : z ∈ s
  · rw [flip_edge_other a (h z hz).1, flip_edge_other a (h z hz).2]
  · simp [hz]

/-- Adding a fresh pair of required bits keeps one quarter of the old failures. -/
theorem fair_quarter (z : Fin n) (p : FairWord n → Prop) (hne : x ≠ z)
    (left : ∀ a, p (flipEdge x z a) ↔ p a)
    (right : ∀ a, p (flipEdge z y a) ↔ p a) :
    4 * badCount (fun a => p a ∨ ¬ (fairRows n a x z ∧ fairRows n a z y))
      (List.finRange (2^(n*n))) = badCount p (List.finRange (2^(n*n))) := by
  let t := fun a => fairRows n a x z
  let u := fun a => fairRows n a z y
  have hl := fair_half p (fun a => ¬ t a) (flipEdge x z)
    (flip_edge_twice x z) left (fun a => not_congr (flip_edge_self x z a))
  have hr := fair_half (fun a => p a ∨ ¬ t a) (fun a => ¬ u a) (flipEdge z y)
    (flip_edge_twice z y)
    (fun a => or_congr (right a) (not_congr (flip_edge_other a (Or.inl (Ne.symm hne)))))
    (fun a => not_congr (flip_edge_self z y a))
  have hn : (fun a => p a ∨ ¬ (t a ∧ u a)) =
      (fun a => (p a ∨ ¬ t a) ∨ ¬ u a) := by
    funext a
    apply propext
    grind
  change 4 * badCount (fun a => p a ∨ ¬ (t a ∧ u a)) _ = _
  rw [hn]
  have twice (a b c : Nat) (e₁ : 2*b = a) (e₂ : 2*c = b) : 4*c = a := by omega
  exact twice _ _ _ hl hr

theorem via_new_pair (z : Fin n) (s : List (Fin n))
    (hz : z ∉ s) (hx : x ∉ z :: s) :
    4 * badCount (viaList x y (z :: s)) (List.finRange (2^(n*n))) =
    3 * badCount (viaList x y s) (List.finRange (2^(n*n))) := by
  simp only [List.mem_cons, not_or] at hx
  let p := viaList x y s
  let t := fun a => fairRows n a x z
  let u := fun a => fairRows n a z y
  let l := List.finRange (2^(n*n))
  have left : ∀ a, p (flipEdge x z a) ↔ p a := by
    apply via_unchanged
    intro w hw
    exact ⟨Or.inr (fun h => hz (h.symm ▸ hw)), Or.inl (fun h => hx.2 (h.symm ▸ hw))⟩
  have right : ∀ a, p (flipEdge z y a) ↔ p a := by
    apply via_unchanged
    intro w hw
    exact ⟨Or.inl (Ne.symm hx.1), Or.inl (fun h => hz (h.symm ▸ hw))⟩
  have hq := fair_quarter x y z p hx.1 left right
  have he : viaList x y (z :: s) = fun a => p a ∨ (t a ∧ u a) := by
    funext a
    apply propext
    simp [p, t, u, viaList, or_comm]
  have splitCount := bad_count_split p (fun a => t a ∧ u a) l
  rw [he]
  have combine (a c d : Nat) (e₁ : 4*c = a) (e₂ : d + c = a) : 4*d = 3*a := by omega
  exact combine _ _ _ hq splitCount

theorem via_list_count (s : List (Fin n)) (nd : s.Nodup) (hx : x ∉ s) :
    4^s.length * badCount (viaList x y s) (List.finRange (2^(n*n))) =
    3^s.length * 2^(n*n) := by
  induction s with
  | nil =>
    have h := bad_count_full (viaList x y []) (by simp [viaList]) (List.finRange (2^(n*n)))
    simp only [h, List.length_finRange, List.length_nil, Nat.pow_zero, Nat.one_mul]
  | cons z s ih =>
    obtain ⟨hz, hs⟩ := List.nodup_cons.mp nd
    have hi := ih hs (fun he => hx (List.mem_cons_of_mem z he))
    rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, via_new_pair x y z s hz hx,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (4^s.length) 3, Nat.mul_assoc, hi]
    ac_rfl

end Paths

/-- Only the source is excluded from the list of intermediates. In particular,
loops at the destination are allowed when the endpoints are distinct. -/
theorem fair_pair_bound {n : Nat} (x y : Fin n) :
    4^(n-1) * badCount (fun a => ∃ z, fairRows n a x z ∧ fairRows n a z y)
      (List.finRange (2^(n*n))) ≤ 3^(n-1) * 2^(n*n) := by
  let s := (List.finRange n).erase x
  have hd := List.nodup_finRange n
  have he : s.length = n-1 := by
    rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange]
  have hn : x ∉ s := by
    rw [hd.mem_erase_iff]
    simp
  have h := via_list_count x y s (hd.erase x) hn
  rw [he] at h
  apply Nat.le_trans _ (Nat.le_of_eq h)
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  rintro a ⟨z, _, h₁, h₂⟩
  exact ⟨z, h₁, h₂⟩

/-- The proportion failing two-step reachability is at most n^2 (3/4)^(n-1). -/
theorem two_steps_count (n : Nat) :
    4^(n-1) * fairFailures (fun _ R => twoSteps R) n ≤
      n * (n * (3^(n-1) * 2^(n*n))) := by
  let words := List.finRange (2^(n*n))
  let b := 3^(n-1) * 2^(n*n)
  let d := 4^(n-1)
  let p := fun (x y : Fin n) (a : FairWord n) => ∃ z, fairRows n a x z ∧ fairRows n a z y
  have row (x : Fin n) : d * badCount (fun a => ∀ y, p x y a) words ≤ n*b := by
    have h := bad_count_universal (p x) words (List.finRange n) d b (fair_pair_bound x)
    simpa only [List.mem_finRange, forall_const, List.length_finRange] using h
  have h := bad_count_universal (fun x a => ∀ y, p x y a)
    words (List.finRange n) d (n*b) row
  simp only [List.mem_finRange, forall_const, List.length_finRange] at h
  exact h

/-- The cubic majorant is preserved from n = 10 onwards because
3 * 11^3 ≤ 4 * 10^3. All comparisons are on natural numbers. -/
theorem two_steps_cubic (n : Nat) (hn : 10 ≤ n) :
    n^3 * 3^(n-1) ≤ 1000 * 4^(n-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => decide
  | succ j ih =>
    let m := 10+j
    have hm : 10 ≤ m := Nat.le_add_right _ _
    have grow : (m+1)^3 * 3 ≤ m^3 * 4 := by
      have h := Nat.pow_le_pow_left (show 10*(m+1) ≤ 11*m by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at h
      change 1000 * (m+1)^3 ≤ 1331 * m^3 at h
      omega
    change m^3 * 3^(m-1) ≤ 1000 * 4^(m-1) at ih
    change (m+1)^3 * 3^(m+1-1) ≤ 1000 * 4^(m+1-1)
    rw [show m+1-1 = (m-1)+1 by omega, Nat.pow_succ 3, Nat.pow_succ 4]
    calc
      _ = ((m+1)^3 * 3) * 3^(m-1) := by ac_rfl
      _ ≤ (m^3 * 4) * 3^(m-1) := Nat.mul_le_mul_right _ grow
      _ = (m^3 * 3^(m-1)) * 4 := by ac_rfl
      _ ≤ (1000 * 4^(m-1)) * 4 := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem two_steps_rate (n : Nat) (hn : 10 ≤ n) :
    n * fairFailures (fun _ R => twoSteps R) n ≤ 1000 * 2^(n*n) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 4) (n := n-1) (by decide))
  calc
    _ = n * (4^(n-1) * fairFailures (fun _ R => twoSteps R) n) := by ac_rfl
    _ ≤ n * (n * (n * (3^(n-1) * 2^(n*n)))) := Nat.mul_le_mul_left n (two_steps_count n)
    _ = (n^3 * 3^(n-1)) * 2^(n*n) := by
      rw [Nat.pow_succ n 2, Nat.pow_two]
      ac_rfl
    _ ≤ (1000 * 4^(n-1)) * 2^(n*n) := Nat.mul_le_mul_right _ (two_steps_cubic n hn)
    _ = _ := by ac_rfl

theorem fair_two_steps : fairLimit (fun _ R => twoSteps R) := by
  intro k _
  refine ⟨1000*k + 10, ?_⟩
  intro n hn
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = k * (n * fairFailures (fun _ R => twoSteps R) n) := by ac_rfl
    _ ≤ k * (1000 * 2^(n*n)) := Nat.mul_le_mul_left _ (two_steps_rate n (by omega))
    _ = (1000*k) * 2^(n*n) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

end RandomKripke
