import RandomKripke.TestHierarchy

/-! Normal extensions in each language separately. We compare two sets
of generators even when an arbitrary finite list of almost-sure formulas
may be added first. Index k denotes the positive cycle length k+1. -/

namespace RandomKripke

/-- Restrict both initial formulas and every rule to the chosen language. -/
inductive DerivesIn (u : Bool) (P : Formula → Prop) : Formula → Prop where
  | ax {a} : inFragment u a → P a → DerivesIn u P a
  | mp {a b} : DerivesIn u P a → DerivesIn u P (.neg (.conj a (.neg b))) →
      DerivesIn u P b
  | sub {a} (σ : Nat → Formula) : (∀ n, inFragment u (σ n)) →
      DerivesIn u P a → DerivesIn u P (substitute σ a)
  | nec {a} : DerivesIn u P a → DerivesIn u P (.neg (.dia (.neg a)))
  | globalNec {a} : u = true → DerivesIn u P a → DerivesIn u P (.globalBox a)

variable {u : Bool} {P Q : Formula → Prop} {a : Formula}

theorem fragment_sub (σ : Nat → Formula) (hs : ∀ n, inFragment u (σ n))
    (ha : inFragment u a) : inFragment u (substitute σ a) := by
  induction a with
  | atom n => exact hs n
  | neg _ ih | dia _ ih => exact ih ha
  | conj _ _ ih jh => exact ⟨ih ha.1,jh ha.2⟩
  | globalBox _ ih => exact ⟨ha.1,ih ha.2⟩

theorem proof_in_fragment (h : DerivesIn u P a) : inFragment u a := by
  induction h with
  | ax ha _ => exact ha
  | mp _ _ _ jh => exact jh.2
  | sub σ hs _ ih => exact fragment_sub σ hs ih
  | nec _ ih => exact ih
  | globalNec hu _ ih => exact ⟨hu,ih⟩

theorem forget_fragment (h : DerivesIn u P a) : Derives P a := by
  induction h with
  | ax _ ha => exact Derives.ax ha
  | mp _ _ ih jh => exact Derives.mp ih jh
  | sub σ _ _ ih => exact Derives.sub σ ih
  | nec _ ih => exact Derives.nec ih
  | globalNec _ _ ih => exact Derives.globalNec ih

theorem extend_proof (h : ∀ b, inFragment u b → P b → DerivesIn u Q b)
    (ha : DerivesIn u P a) : DerivesIn u Q a := by
  induction ha with
  | ax hb hp => exact h _ hb hp
  | mp _ _ ih jh => exact DerivesIn.mp ih jh
  | sub σ hs _ ih => exact DerivesIn.sub σ hs ih
  | nec _ ih => exact DerivesIn.nec ih
  | globalNec hu _ ih => exact DerivesIn.globalNec hu ih

def fairFormula (a : Formula) := fairLimit (fun _ R => valid R a)

def cycleTheory (B : Nat → Nat → Prop) (u : Bool) (S : Nat → Prop) :=
  DerivesIn u (fun a => valid B a ∨ ∃ k, S k ∧ a = cycleSeparator u (k+1))

variable {B : Nat → Nat → Prop} {S T : Nat → Prop} {k : Nat}

theorem selected_generator (hk : S k) :
    cycleTheory B u S (cycleSeparator u (k+1)) :=
  DerivesIn.ax (one_letter_in_fragment (cycle_separator_one_letter _ _))
    (Or.inr ⟨k,hk,rfl⟩)

theorem theory_interval (ext : realizesExtensions B) (u : Bool) (S : Nat → Prop) :
    (∀ b, inFragment u b → valid B b → cycleTheory B u S b) ∧
    (∀ b, cycleTheory B u S b → inFragment u b ∧ fairFormula b) := by
  refine ⟨fun _ hu hb => DerivesIn.ax hu (Or.inl hb),?_⟩
  intro b h
  refine ⟨proof_in_fragment h,typical_derivation fairTypical ?_ (forget_fragment h)⟩
  rintro c (hb | ⟨j,_,rfl⟩)
  · exact fair_base_validity ext hb
  · exact (test_logic_gap ext u (by omega : 1 ≤ j+1) (by omega : 0 < j+1)).2.1

theorem omitted_cycle_model (ext : realizesExtensions B) (hk : ¬ S k)
    (h : cycleTheory B u S a) : valid (cycle (k+1)) a := by
  refine sound ?_ (forget_fragment h)
  rintro b (hb | ⟨j,hj,rfl⟩)
  · obtain ⟨f,hf⟩ := extension_cycle_image ext (k+1)
    exact image_valid hf hb
  · exact (cycle_separator_exact u (by omega : 0 < j+1)).mpr
      (fun he => hk (Nat.succ.inj he ▸ hj))

theorem theory_order (ext : realizesExtensions B) (u : Bool) (S T : Nat → Prop) :
    (∀ b, cycleTheory B u S b → cycleTheory B u T b) ↔ (∀ k, S k → T k) := by
  constructor
  · intro h k hk
    apply Classical.byContradiction
    intro hn
    exact cycle_separator_fails u _ (omitted_cycle_model ext hn (h _ (selected_generator hk)))
  · intro h b hb
    refine extend_proof ?_ hb
    rintro c hc (hv | ⟨i,hi,rfl⟩)
    · exact DerivesIn.ax hc (Or.inl hv)
    · exact selected_generator (h i hi)

/-- The source may use all its theorems, plus an arbitrary family of helpers. -/
def withHelp (u : Bool) (source helpers : Formula → Prop) :=
  DerivesIn u (fun b => source b ∨ helpers b)

def coversWith (u : Bool) (source target helpers : Formula → Prop) :=
  ∀ b, target b → withHelp u source helpers b

def finiteCover (u : Bool) (source target : Formula → Prop) :=
  ∃ Γ : List Formula, (∀ b ∈ Γ, inFragment u b ∧ fairFormula b) ∧
    coversWith u source target (fun b => b ∈ Γ)

def testHelp (u : Bool) (d : Nat) (b : Formula) :=
  inFragment u b ∧ fairFormula b ∧ ∃ V : Fin d → Formula, testsIn V b

def almostIncluded (S T : Nat → Prop) := ∃ N, ∀ k ≥ N, S k → T k

theorem cover_by_generators (h : ∀ i, S i → T i ∨ P (cycleSeparator u (i+1))) :
    coversWith u (cycleTheory B u T) (cycleTheory B u S) P := by
  intro b hb
  refine extend_proof ?_ hb
  rintro c hc (hv | ⟨i,hi,rfl⟩)
  · exact DerivesIn.ax hc (Or.inl (DerivesIn.ax hc (Or.inl hv)))
  · apply DerivesIn.ax hc
    exact (h i hi).imp (fun ht => selected_generator ht) id

/-- A missing length forces at least one helper to fail on that cycle.
Even the unrestricted proof system cannot avoid this obstruction. -/
theorem helper_required (ext : realizesExtensions B) (hk : ¬ T k)
    (h : Derives (fun b => cycleTheory B u T b ∨ P b) (cycleSeparator u (k+1))) :
    ∃ b, P b ∧ ¬ valid (cycle (k+1)) b := by
  apply Classical.byContradiction
  intro hn
  apply cycle_separator_fails u (k+1)
  refine sound ?_ h
  rintro b (ht | hp)
  · exact omitted_cycle_model ext hk ht
  · exact Classical.byContradiction (fun hf => hn ⟨b,hp,hf⟩)

theorem fair_on_long_cycles (hf : fairFormula a) (hc : cost a < k+1) :
    valid (cycle (k+1)) a :=
  cycle_transfer _ _ hc (fun i => frequent_repair_valid
    (repairs_frequent _ (by omega) i) hf)

theorem missing_list {N : Nat} (h : ∀ i ≥ N, S i → T i) :
    ∃ l : List Nat, (∀ i ∈ l, i < N) ∧ (∀ i ∈ l, S i) ∧
      (∀ i, S i → T i ∨ i ∈ l) := by
  classical
  refine ⟨(List.range N).filter (fun i => decide (S i ∧ ¬ T i)),?_,?_,?_⟩
  · exact fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  · intro i hi
    exact (of_decide_eq_true (List.mem_filter.mp hi).2 : S i ∧ ¬ T i).1
  · intro i hs
    by_cases ht : T i
    · exact Or.inl ht
    · have hi : i < N := Nat.lt_of_not_ge (fun he => ht (h i he hs))
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ⟨hs,ht⟩⟩)

theorem finite_cover_iff (ext : realizesExtensions B) (u : Bool) (S T : Nat → Prop) :
    finiteCover u (cycleTheory B u T) (cycleTheory B u S) ↔ almostIncluded S T := by
  constructor
  · rintro ⟨Γ,hΓ,h⟩
    refine ⟨budget Γ,?_⟩
    intro i hi hs
    apply Classical.byContradiction
    intro ht
    obtain ⟨b,hb,hbad⟩ := helper_required ext ht (forget_fragment (h _ (selected_generator hs)))
    have le := within Γ b hb
    exact hbad (fair_on_long_cycles (hΓ b hb).2 (by omega))
  · rintro ⟨N,hN⟩
    obtain ⟨l,_,hs,hl⟩ := missing_list hN
    refine ⟨l.map (fun i => cycleSeparator u (i+1)),?_,cover_by_generators ?_⟩
    · intro b hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact (theory_interval ext u S).2 _ (selected_generator (hs j hj))
    · intro i hi
      exact (hl i hi).imp_right (fun hm => List.mem_map.mpr ⟨i,hm,rfl⟩)

theorem bounded_cover_tail (ext : realizesExtensions B) {d : Nat}
    (h : coversWith u (cycleTheory B u T) (cycleTheory B u S) (testHelp u d)) :
    ∀ i ≥ d, S i → T i := by
  intro i hi hs
  apply Classical.byContradiction
  intro ht
  obtain ⟨b,⟨_,hf,V,hV⟩,hbad⟩ :=
    helper_required ext ht (forget_fragment (h _ (selected_generator hs)))
  exact hbad (cycle_test_transfer (by omega : d < i+1) hV (fun j =>
    frequent_repair_valid (repairs_frequent _ (by omega) j) hf))

theorem universal_cover_iff (ext : realizesExtensions B) (d : Nat) (S T : Nat → Prop) :
    coversWith true (cycleTheory B true T) (cycleTheory B true S) (testHelp true d) ↔
      ∀ i ≥ d, S i → T i := by
  refine ⟨bounded_cover_tail ext,?_⟩
  intro h
  apply cover_by_generators
  intro i hs
  by_cases hi : d ≤ i
  · exact Or.inl (h i hi hs)
  · obtain ⟨hf,ha⟩ := (theory_interval ext true S).2 _ (selected_generator hs)
    let V := fun j : Fin d => backName j.val
    refine Or.inr ⟨hf,ha,V,tests_mono ?_ (universal_separator_tests (i+1))⟩
    intro j
    exact ⟨⟨j.val,by omega⟩,rfl⟩

def cycleBundle (u : Bool) (l : List Nat) :=
  andOver (fun i => cycleSeparator u (i+1)) l

theorem bundle_one_letter (u : Bool) (l : List Nat) :
    usesOnlyZero u (cycleBundle u l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i _ ih => exact ⟨cycle_separator_one_letter u (i+1),ih⟩

theorem bundle_in_theory {l : List Nat} (hs : ∀ i ∈ l, S i) :
    cycleTheory B u S (cycleBundle u l) := by
  induction l with
  | nil =>
    apply DerivesIn.ax (one_letter_in_fragment (bundle_one_letter u []))
    exact Or.inl (fun _ _ h => h.2 h.1)
  | cons i l ih =>
    have left : cycleTheory B u S (cycleSeparator u (i+1)) :=
      selected_generator (hs i (by simp))
    have right := ih (fun j hj => hs j (by simp [hj]))
    have hl := proof_in_fragment left
    have hr := proof_in_fragment right
    refine DerivesIn.mp right (DerivesIn.mp left ?_)
    apply DerivesIn.ax
    · exact ⟨hl,hr,hl,hr⟩
    · exact Or.inl (fun _ _ h => h.2 (fun g => g.2 ⟨h.1,g.1⟩))

theorem bundle_covers {l : List Nat} (hl : ∀ i, S i → T i ∨ i ∈ l) :
    coversWith u (cycleTheory B u T) (cycleTheory B u S) (fun b => b = cycleBundle u l) := by
  intro b hb
  refine extend_proof ?_ hb
  rintro c hc (hv | ⟨i,hi,rfl⟩)
  · exact DerivesIn.ax hc (Or.inl (DerivesIn.ax hc (Or.inl hv)))
  rcases hl i hi with ht | hi'
  · exact DerivesIn.ax hc (Or.inl (selected_generator ht))
  have hg := one_letter_in_fragment (bundle_one_letter u l)
  refine DerivesIn.mp (DerivesIn.ax hg (Or.inr rfl)) ?_
  refine DerivesIn.ax ⟨hg,hc⟩ ?_
  apply Or.inl
  refine DerivesIn.ax ⟨hg,hc⟩ ?_
  apply Or.inl
  intro v x h
  exact h.2 ((and_over_iff B v x _ l).mp h.1 i hi')

theorem shared_bundle_tests {l : List Nat} {d : Nat} (hl : ∀ i ∈ l, i < d) :
    testsIn (fun j : Fin d => backName j.val) (cycleBundle true l) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons i l ih =>
    have hi := hl i (by simp)
    refine ⟨tests_mono ?_ (universal_separator_tests (i+1)),ih ?_⟩
    · intro j
      exact ⟨⟨j.val,by omega⟩,rfl⟩
    · exact fun k hk => hl k (by simp [hk])

theorem single_formula_iff (ext : realizesExtensions B) (u : Bool) (S T : Nat → Prop) :
    (∃ b, usesOnlyZero u b ∧ cycleTheory B u S b ∧
      coversWith u (cycleTheory B u T) (cycleTheory B u S) (fun c => c = b)) ↔
    almostIncluded S T := by
  constructor
  · rintro ⟨b,_,hb,h⟩
    apply (finite_cover_iff ext u S T).mp
    refine ⟨[b],?_,?_⟩
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact (theory_interval ext u S).2 _ hb
    · simpa only [List.mem_singleton] using h
  · rintro ⟨N,h⟩
    obtain ⟨l,_,hs,hl⟩ := missing_list h
    exact ⟨_,bundle_one_letter u l,bundle_in_theory hs,bundle_covers hl⟩

theorem optimal_supplement_iff (ext : realizesExtensions B) (d : Nat) (S T : Nat → Prop) :
    (∃ b, usesOnlyZero true b ∧ cycleTheory B true S b ∧
      testsIn (fun j : Fin d => backName j.val) b ∧
      coversWith true (cycleTheory B true T) (cycleTheory B true S) (fun c => c = b)) ↔
    ∀ i ≥ d, S i → T i := by
  constructor
  · rintro ⟨b,_,hb,hb',h⟩
    obtain ⟨hf,ha⟩ := (theory_interval ext true S).2 b hb
    apply (universal_cover_iff ext d S T).mp
    intro c hc
    refine extend_proof ?_ (h c hc)
    rintro f hu (hs | rfl)
    · exact DerivesIn.ax hu (Or.inl hs)
    · exact DerivesIn.ax hu (Or.inr ⟨hf,ha,_,hb'⟩)
  · intro h
    obtain ⟨l,hd,hs,hl⟩ := missing_list h
    exact ⟨_,bundle_one_letter true l,bundle_in_theory hs,shared_bundle_tests hd,bundle_covers hl⟩

theorem bounded_cover_iff_finite (ext : realizesExtensions B) (u : Bool) (S T : Nat → Prop) :
    (∃ d, coversWith u (cycleTheory B u T) (cycleTheory B u S) (testHelp u d)) ↔
    finiteCover u (cycleTheory B u T) (cycleTheory B u S) := by
  rw [finite_cover_iff ext]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,bounded_cover_tail ext h⟩
  · intro hs
    obtain ⟨b,_,hb,h⟩ := (single_formula_iff ext u S T).mpr hs
    obtain ⟨hf,ha⟩ := (theory_interval ext u S).2 b hb
    refine ⟨cost b,?_⟩
    intro c hc
    refine extend_proof ?_ (h c hc)
    rintro f hu (ht | rfl)
    · exact DerivesIn.ax hu (Or.inl ht)
    · exact DerivesIn.ax hu (Or.inr ⟨hf,ha,finite_test_table _⟩)

/-- Direct statement of the relative basis problem with all intermediate
lines, substitutions and rules confined to the selected language. -/
theorem no_relative_basis_in (ext : realizesExtensions B) (u : Bool) :
    ¬ ∃ Γ : List Formula, (∀ b ∈ Γ, inFragment u b) ∧
      ∀ b, DerivesIn u (fun c => valid B c ∨ c ∈ Γ) b ↔ inFragment u b ∧ fairFormula b := by
  rintro ⟨Γ,hΓ,h⟩
  apply extension_no_finite_basis ext u
  refine ⟨Γ,?_,?_⟩
  · exact fun b hb => (h b).mp (DerivesIn.ax (hΓ b hb) (Or.inr hb))
  · exact fun b hu hf => forget_fragment ((h b).mpr ⟨hu,hf⟩)

theorem no_bit_frame_basis_in (u : Bool) :
    ¬ ∃ Γ : List Formula, (∀ b ∈ Γ, inFragment u b) ∧
      ∀ b, DerivesIn u (fun c => valid bitFrame c ∨ c ∈ Γ) b ↔
        inFragment u b ∧ fairLimit (fun _ R => valid R b) :=
  no_relative_basis_in bit_frame_extensions u

end RandomKripke
