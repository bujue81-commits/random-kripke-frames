import RandomKripke.InvisibleEdge

/-! A one-letter formula for the cyclic missed-set obstruction.
Only the standard library is needed. The final reduction uses explicit
frame hypotheses, with no assumption that some separating formula exists. -/

namespace RandomKripke
open Formula

def nextIndex {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem cycle_next_val {m : Nat} (i : Fin m) :
    (nextIndex i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  change (i.val + 1) % m = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + 1 = m by omega, Nat.mod_self]

theorem cycle_next_inj {m : Nat} (i j : Fin m) :
    nextIndex i = nextIndex j ↔ i = j := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [cycle_next_val, cycle_next_val] at hv
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  · exact fun h => congrArg nextIndex h

/-- A mark at the last peripheral point, iterated backwards. -/
def backName : Nat → Formula
  | 0 => atom 0
  | k+1 => neg (dia (backName k))

def cycleName {m : Nat} (i : Fin m) := backName (m - 1 - i.val)

def lastColour (m : Nat) (_ : Nat) (x : Option (Fin m)) : Prop :=
  ∃ i : Fin m, i.val + 1 = m ∧ x = some i

theorem cycle_miss_singleton {m : Nat} (i : Fin m) (x : Option (Fin m)) :
    ¬ cycle m x (some (nextIndex i)) ↔ x = some i := by
  cases x with
  | none => simp [cycle]
  | some j =>
    change ¬ (some (nextIndex i) ≠ some (nextIndex j)) ↔ some j = some i
    simp [cycle_next_inj, eq_comm]

theorem backwards_correct {m : Nat} (k : Nat) (i : Fin m) (hi : i.val + k + 1 = m)
    (x : Option (Fin m)) :
    holds (cycle m) (lastColour m) (backName k) x ↔ x = some i := by
  induction k generalizing i x with
  | zero =>
    change lastColour m 0 x ↔ _
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact congrArg some (Fin.ext (by omega))
    · exact fun hx => ⟨i, by omega, hx⟩
  | succ k ih =>
    have hs : (nextIndex i).val + k + 1 = m := by
      rw [cycle_next_val]
      split <;> omega
    rw [backName, holds, holds, ← cycle_miss_singleton]
    simp only [ih (nextIndex i) hs, exists_eq_right]

theorem cycle_name_correct {m : Nat} (i : Fin m) (x : Option (Fin m)) :
    holds (cycle m) (lastColour m) (cycleName i) x ↔ x = some i :=
  backwards_correct _ i (by omega) x

def andOver {α : Type} (f : α → Formula) : List α → Formula
  | [] => neg (conj (atom 0) (neg (atom 0)))
  | i :: rest => conj (f i) (andOver f rest)

def allIndices {m : Nat} (f : Fin m → Formula) := andOver f (List.finRange m)

def equivalent (a b : Formula) :=
  conj (neg (conj a (neg b))) (neg (conj b (neg a)))

def boxHere (a : Formula) := neg (dia (neg a))

def everywhere (useU : Bool) (a : Formula) :=
  if useU then globalBox a else boxHere (boxHere a)

def disjointNames (m : Nat) :=
  allIndices fun i : Fin m => allIndices fun j : Fin m =>
    if i = j then neg (conj (atom 0) (neg (atom 0)))
    else neg (conj (cycleName i) (cycleName j))

def cycleConstraints (m : Nat) :=
  conj (disjointNames m)
    (allIndices fun i : Fin m =>
      equivalent (cycleName i) (neg (dia (cycleName (nextIndex i)))))

def cycleSeparator (useU : Bool) (m : Nat) :=
  neg (conj (allIndices fun i : Fin m => dia (cycleName i))
    (everywhere useU (cycleConstraints m)))

/-- The probability input concerns disjoint nonempty sets, not valuations. -/
def missedCycle {X : Type} (R : X → X → Prop) (m : Nat) :=
  ∃ A : Fin m → X → Prop,
    (∀ i, ∃ x, A i x) ∧
    (∀ i j, i ≠ j → ∀ x, ¬ (A i x ∧ A j x)) ∧
    ∀ i x, A i x ↔ ¬ ∃ y, R x y ∧ A (nextIndex i) y

def twoSteps {X : Type} (R : X → X → Prop) :=
  ∀ x y, ∃ z, R x z ∧ R z y

section Interpretation

variable {X : Type} (R : X → X → Prop) (v : Nat → X → Prop) (x : X)

theorem and_over_iff {α : Type} (f : α → Formula) (l : List α) :
    holds R v (andOver f l) x ↔ ∀ i ∈ l, holds R v (f i) x := by
  induction l with
  | nil => simp [andOver, holds]
  | cons a l ih => simp [andOver, holds, ih]

theorem all_indices_iff {m : Nat} (f : Fin m → Formula) :
    holds R v (allIndices f) x ↔ ∀ i, holds R v (f i) x := by
  simp [allIndices, and_over_iff, List.mem_finRange]

theorem equivalent_iff (a b : Formula) :
    holds R v (equivalent a b) x ↔ (holds R v a x ↔ holds R v b x) := by
  simp only [equivalent, holds]
  exact ⟨fun h => ⟨fun ha => Classical.byContradiction (fun hn => h.1 ⟨ha, hn⟩),
                    fun hb => Classical.byContradiction (fun hn => h.2 ⟨hb, hn⟩)⟩,
    fun h => ⟨fun p => p.2 (h.mp p.1), fun p => p.2 (h.mpr p.1)⟩⟩

theorem box_here_iff (a : Formula) :
    holds R v (boxHere a) x ↔ ∀ y, R x y → holds R v a y := by
  simp [boxHere, holds]

theorem everywhere_iff (useU : Bool) (h : useU = false → twoSteps R) (a : Formula) :
    holds R v (everywhere useU a) x ↔ ∀ y, holds R v a y := by
  cases useU with
  | true => exact Iff.rfl
  | false =>
    simp only [everywhere, Bool.false_eq_true, ite_false, box_here_iff]
    constructor
    · intro hh y
      obtain ⟨z, hxz, hzy⟩ := h rfl x y
      exact hh z hxz y hzy
    · exact fun hh _ _ y _ => hh y

theorem disjoint_names_iff (m : Nat) :
    holds R v (disjointNames m) x ↔
      ∀ i j : Fin m, i ≠ j →
        ¬ (holds R v (cycleName i) x ∧ holds R v (cycleName j) x) := by
  unfold disjointNames
  simp only [all_indices_iff]
  constructor
  · intro h i j hij
    simpa only [hij, ite_false, holds] using h i j
  · intro h i j
    by_cases he : i = j
    · simp [he, holds]
    · simp only [he, ite_false, holds]
      exact h i j he

theorem cycle_constraints_iff (m : Nat) :
    holds R v (cycleConstraints m) x ↔
    (∀ i j : Fin m, i ≠ j →
        ¬ (holds R v (cycleName i) x ∧ holds R v (cycleName j) x)) ∧
    (∀ i : Fin m, holds R v (cycleName i) x ↔
      ¬ ∃ y, R x y ∧ holds R v (cycleName (nextIndex i)) y) := by
  simp only [cycleConstraints, holds, disjoint_names_iff, all_indices_iff, equivalent_iff]

end Interpretation

/-- Outside the exceptional events of the probability proof, the formula is valid. -/
theorem cycle_separator_valid {X : Type} (R : X → X → Prop) (useU : Bool) (m : Nat)
    (hs : useU = false → twoSteps R) (hn : ¬ missedCycle R m) :
    valid R (cycleSeparator useU m) := by
  intro v x
  unfold cycleSeparator
  rw [holds, holds, all_indices_iff, everywhere_iff R v x useU hs]
  rintro ⟨hit, all⟩
  have conditions := fun y => (cycle_constraints_iff R v y m).mp (all y)
  apply hn
  refine ⟨fun i y => holds R v (cycleName i) y, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨y, _, hy⟩ := hit i
    exact ⟨y, hy⟩
  · exact fun i j h y => (conditions y).1 i j h
  · exact fun i y => (conditions y).2 i

theorem cycle_separator_fails (useU : Bool) (m : Nat) :
    ¬ valid (cycle m) (cycleSeparator useU m) := by
  intro h
  have ht : twoSteps (cycle m) := by
    intro x y
    refine ⟨none, ?_, True.intro⟩
    cases x <;> simp [cycle]
  have bad := h (lastColour m) none
  unfold cycleSeparator at bad
  rw [holds, holds, all_indices_iff, everywhere_iff _ _ _ useU (fun _ => ht)] at bad
  apply bad
  constructor
  · intro i
    exact ⟨some i, True.intro, (cycle_name_correct i _).mpr rfl⟩
  · intro y
    rw [cycle_constraints_iff]
    constructor
    · intro i j hij hpair
      have hi := (cycle_name_correct i y).mp hpair.1
      have hj := (cycle_name_correct j y).mp hpair.2
      exact hij (Option.some.inj (hi.symm.trans hj))
    · intro i
      simp only [cycle_name_correct, exists_eq_right, cycle_miss_singleton]

/-- Syntax guard. False also rules out the universal box. -/
def usesOnlyZero (useU : Bool) : Formula → Prop
  | atom n => n = 0
  | neg a | dia a => usesOnlyZero useU a
  | conj a b => usesOnlyZero useU a ∧ usesOnlyZero useU b
  | globalBox a => useU = true ∧ usesOnlyZero useU a

theorem one_letter_name (useU : Bool) {m : Nat} (i : Fin m) :
    usesOnlyZero useU (cycleName i) := by
  unfold cycleName
  generalize m - 1 - i.val = k
  induction k with
  | zero => exact rfl
  | succ k ih => exact ih

theorem one_letter_list (useU : Bool) {m : Nat} (f : Fin m → Formula)
    (hf : ∀ i, usesOnlyZero useU (f i)) : usesOnlyZero useU (allIndices f) := by
  unfold allIndices
  induction List.finRange m with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => exact ⟨hf i, ih⟩

theorem cycle_separator_one_letter (useU : Bool) (m : Nat) :
    usesOnlyZero useU (cycleSeparator useU m) := by
  have hc : usesOnlyZero useU (cycleConstraints m) := by
    unfold cycleConstraints
    rw [usesOnlyZero]
    constructor
    · unfold disjointNames
      apply one_letter_list
      intro i
      apply one_letter_list
      intro j
      split
      · exact ⟨rfl,rfl⟩
      · exact ⟨one_letter_name useU i, one_letter_name useU j⟩
    · apply one_letter_list
      intro i
      simp only [equivalent, usesOnlyZero, one_letter_name, and_self]
  unfold cycleSeparator
  rw [usesOnlyZero, usesOnlyZero]
  constructor
  · exact one_letter_list useU _ (fun i => one_letter_name useU i)
  · cases useU
    · exact hc
    · exact ⟨rfl, hc⟩

/-- Events range over all labelled finite frames. -/
abbrev LabelledEvent := (n : Nat) → (Fin n → Fin n → Prop) → Prop

/-- Abstract properties of probability-one limits used in the reduction. -/
structure TypicalFrames where
  typical : LabelledEvent → Prop
  mono : ∀ {P Q : LabelledEvent}, typical P →
    (∀ n R, P n R → Q n R) → typical Q
  meet : ∀ {P Q : LabelledEvent}, typical P → typical Q →
    typical (fun n R => P n R ∧ Q n R)
  possible : ∀ {P : LabelledEvent}, typical P → ∃ n R, P n R

def typicalValidity (T : TypicalFrames) (a : Formula) :=
  T.typical (fun _ R => valid R a)

/-- Purely structural hypotheses. The two image estimates and the two-step
event are the probabilistic inputs. The base is any frame mapping onto
all the cycles. No separation or validity hypothesis is assumed. -/
theorem one_letter_gap {Y : Type} (B : Y → Y → Prop) (T : TypicalFrames)
    (hb : ∀ m, 2 ≤ m → ∃ f, mapsOnto B (cycle m) f)
    (ht : T.typical (fun _ R => twoSteps R))
    (hc : ∀ m, 2 ≤ m → T.typical (fun _ R => ¬ missedCycle R m))
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m,
        T.typical (fun _ R => ∃ f, mapsOnto R (fill (cycle m) (some i)) f))
    (useU : Bool) (Γ : List Formula) (hs : ∀ a ∈ Γ, typicalValidity T a) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      typicalValidity T (cycleSeparator useU m) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) := by
  let m := budget Γ + 2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  refine ⟨m, hm, cycle_separator_one_letter useU m, ?_, ?_⟩
  · apply T.mono (T.meet ht (hc m hm))
    exact fun _ R h => cycle_separator_valid R useU m (fun _ => h.1) h.2
  · have hv : ∀ b, valid B b ∨ b ∈ Γ → valid (cycle m) b := by
      intro b h
      rcases h with h | h
      · obtain ⟨f, hf⟩ := hb m hm
        exact image_valid hf h
      · have hl : cost b < m := Nat.lt_of_le_of_lt (within Γ b h) (by unfold m; omega)
        apply cycle_transfer m b hl
        intro i
        have hvb : T.typical (fun _ R => valid R b) := hs b h
        obtain ⟨_, _, vb, f, hf⟩ := T.possible (T.meet hvb (hp m hm i))
        exact image_valid hf vb
    exact fun d => cycle_separator_fails useU m (sound hv d)

section IndependentFamily

/-- An image of a nonempty cycle that respects successor contains every point. -/
theorem cycle_next_onto {m k : Nat} (hm : 0 < m) (f : Fin m → Fin k)
    (hs : ∀ i, nextIndex (f i) = f (nextIndex i)) :
    ∀ j : Fin k, ∃ i, f i = j := by
  have walk (i : Fin m) (d : Nat) (hd : (f i).val + d < k) :
      ∃ a, (f a).val = (f i).val + d := by
    induction d with
    | zero => exact ⟨i, rfl⟩
    | succ d ih =>
      obtain ⟨a, ha⟩ := ih (by omega)
      refine ⟨nextIndex a, ?_⟩
      rw [← hs, cycle_next_val]
      split <;> omega
  let b : Fin m := ⟨0,hm⟩
  have hb := (f b).isLt
  obtain ⟨a, ha⟩ := walk b (k - 1 - (f b).val) (by omega)
  have hz : (f (nextIndex a)).val = 0 := by
    rw [← hs, cycle_next_val]
    split <;> omega
  intro j
  obtain ⟨u, hu⟩ := walk (nextIndex a) j.val (by omega)
  exact ⟨u, Fin.ext (by omega)⟩

theorem cycle_system_size {k m : Nat} (hm : 0 < m) (h : missedCycle (cycle k) m) :
    m = k := by
  obtain ⟨A, inhabited, disjoint, eqs⟩ := h
  have hit (i : Fin m) : ∃ j : Fin k, A i (some j) := by
    obtain ⟨x, hx⟩ := inhabited i
    cases x with
    | some j => exact ⟨j,hx⟩
    | none =>
      obtain ⟨y,hy⟩ := inhabited (nextIndex i)
      exact False.elim ((eqs i none).mp hx ⟨y,True.intro,hy⟩)
  let f := fun i => Classical.choose (hit i)
  have hf (i) : A i (some (f i)) := Classical.choose_spec (hit i)
  have inj (i j) (hij : i ≠ j) : f i ≠ f j := by
    intro he
    exact disjoint i j hij _ ⟨hf i, he.symm ▸ hf j⟩
  have comm (i) : nextIndex (f i) = f (nextIndex i) := by
    apply Classical.byContradiction
    intro hne
    have edge : cycle k (some (f i)) (some (f (nextIndex i))) :=
      fun he => hne (Option.some.inj he).symm
    exact (eqs i _).mp (hf i) ⟨_,edge,hf _⟩
  have onto := cycle_next_onto hm f comm
  let l := (List.finRange m).map f
  have hn : l.Nodup := by
    unfold l List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => inj _ _ h) (List.nodup_finRange m)
  have h₁ : l ⊆ List.finRange k := fun {j} _ => List.mem_finRange j
  have h₂ : List.finRange k ⊆ l := by
    intro j _
    obtain ⟨i,hi⟩ := onto j
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,hi⟩
  have len := Nat.le_antisymm (hn.length_le_of_subset h₁)
    ((List.nodup_finRange k).length_le_of_subset h₂)
  simpa [l] using len

theorem cycle_separator_exact (useU : Bool) {k m : Nat} (hm : 0 < m) :
    valid (cycle k) (cycleSeparator useU m) ↔ m ≠ k := by
  constructor
  · intro h he
    subst k
    exact cycle_separator_fails useU m h
  · intro h
    apply cycle_separator_valid
    · intro _ x y
      refine ⟨none, ?_, True.intro⟩
      cases x <;> simp [cycle]
    · exact fun hc => h (cycle_system_size hm hc)

/-- Normal closure can recover exactly the chosen generators, even after
arbitrary substitutions. The base only needs to validate on the cycles. -/
def cycleLogic (base : Formula → Prop) (useU : Bool) (S : Nat → Prop) :=
  Derives (fun b => base b ∨ ∃ j, 2 ≤ j ∧ S j ∧ b = cycleSeparator useU j)

theorem cycle_logic_recovers (base : Formula → Prop) (useU : Bool) (S : Nat → Prop)
    (hb : ∀ k, 2 ≤ k → ∀ b, base b → valid (cycle k) b) (m : Nat) (hm : 2 ≤ m) :
    cycleLogic base useU S (cycleSeparator useU m) ↔ S m := by
  constructor
  · intro d
    apply Classical.byContradiction
    intro hn
    apply cycle_separator_fails useU m
    refine sound ?_ d
    intro b h
    rcases h with h | ⟨j,hj,hs,rfl⟩
    · exact hb m hm b h
    · apply (cycle_separator_exact useU (k := m) (m := j) (by omega)).mpr
      intro he
      exact hn (he ▸ hs)
  · intro h
    exact Derives.ax (Or.inr ⟨m,hm,h,rfl⟩)

end IndependentFamily

section FairCounting

/-- Uniform binary encoding, with one independent bit for each ordered pair. -/
def fairRows (n : Nat) (a : Fin (2^(n*n))) (x y : Fin n) : Prop :=
  a.val.testBit (x.val * n + y.val) = true

open Classical in
noncomputable def badCount {α : Type} (P : α → Prop) : List α → Nat
  | [] => 0
  | x :: xs => (if P x then 0 else 1) + badCount P xs

theorem bad_count_mono {α : Type} {P Q : α → Prop}
    (h : ∀ x, P x → Q x) (l : List α) : badCount Q l ≤ badCount P l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [badCount, badCount]
    apply Nat.add_le_add _ ih
    split <;> split <;> grind

theorem bad_count_union {α : Type} (P Q : α → Prop) (l : List α) :
    badCount (fun x => P x ∧ Q x) l ≤ badCount P l + badCount Q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [badCount, badCount, badCount]
    split <;> split <;> split <;> grind

theorem bad_count_full {α : Type} (P : α → Prop)
    (h : ∀ x, ¬ P x) (l : List α) : badCount P l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [badCount, h, ih, Nat.add_comm]

noncomputable def fairFailures (P : LabelledEvent) (n : Nat) :=
  badCount (fun a => P n (fairRows n a)) (List.finRange (2^(n*n)))

/-- The failure fraction is eventually below every positive reciprocal. -/
def fairLimit (P : LabelledEvent) :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n ≥ N, k * fairFailures P n < 2^(n*n)

def fairTypical : TypicalFrames where
  typical := fairLimit
  mono := by
    intro P Q hp h k hk
    obtain ⟨N, hn⟩ := hp k hk
    refine ⟨N, fun n hN => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k ?_) (hn n hN)⟩
    exact bad_count_mono (fun a => h n (fairRows n a)) _
  meet := by
    intro P Q hp hq k hk
    obtain ⟨M, hm⟩ := hp (k+k) (by omega)
    obtain ⟨N, hn⟩ := hq (k+k) (by omega)
    refine ⟨max M N, ?_⟩
    intro n hN
    have h₁ := hm n (by omega)
    have h₂ := hn n (by omega)
    have hu : fairFailures (fun n R => P n R ∧ Q n R) n ≤
        fairFailures P n + fairFailures Q n :=
      bad_count_union (fun a => P n (fairRows n a)) (fun a => Q n (fairRows n a)) _
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hu)
    rw [Nat.mul_add]
    rw [Nat.add_mul] at h₁ h₂
    omega
  possible := by
    intro P hp
    obtain ⟨N, h⟩ := hp 1 (by decide)
    have hn := h N (Nat.le_refl _)
    apply Classical.byContradiction
    intro hno
    have full : ∀ a, ¬ P N (fairRows N a) := fun a ha => hno ⟨N,_,ha⟩
    rw [Nat.one_mul, fairFailures, bad_count_full _ full, List.length_finRange] at hn
    exact Nat.lt_irrefl _ hn

/-- The concrete fair-model reduction. Its assumptions are the countable
frame image property and three finite probability limits, stated as counts. -/
theorem fair_one_letter_gap {Y : Type} (B : Y → Y → Prop)
    (hb : ∀ m, 2 ≤ m → ∃ f, mapsOnto B (cycle m) f)
    (ht : fairLimit (fun _ R => twoSteps R))
    (hc : ∀ m, 2 ≤ m → fairLimit (fun _ R => ¬ missedCycle R m))
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m,
        fairLimit (fun _ R => ∃ f, mapsOnto R (fill (cycle m) (some i)) f))
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  one_letter_gap B fairTypical hb ht hc hp useU Γ hs

end FairCounting

end RandomKripke
