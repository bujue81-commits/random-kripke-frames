import RandomKripke.InternalDecision
import RandomKripke.KernelSeventeen
import RandomKripke.KernelOverlap

/-! Two disjoint reserves, with no full-hit representative requirement.
The two probability inputs concern exact supports and non-mark copies.
The finite presentation equivalence and the guarded FMP use these inputs. -/
namespace RandomKripke
open Formula
variable {X Y : Type} {R : X → X → Prop} {P : Fin 4 → X → Prop}
  {D : Y → Y → Prop} {Q : Fin 4 → Y → Prop}

def fourDisjointData (R : X → X → Prop) (P : Fin 4 → X → Prop) :=
  (∀ i, ∃ x, P i x) ∧ ∀ x,
    (∀ j, P j x → ∀ i, P i x ↔ i = j) ∧
    (((∀ i, ¬ P i x) ∧ reaches R (P 0) x) ∨
      (¬ (∀ i, ¬ P i x) ∧ ¬ reaches R (P 0) x ∧ ¬ reaches R (P 1) x))

def fourDisjointTests : Restriction 4 := fun _ R P => fourDisjointData R P

theorem four_disjoint_unique_mark (cap : markCapacity R) (h : fourDisjointData R P) :
    ∀ x y, P 1 x → P 1 y → x = y := by
  apply cap (P 0) (P 1) (fun x hb ha => (by decide : (0 : Fin 4) ≠ 1)
    (((h.2 x).1 1 hb 0).mp ha))
  · intro x y hx hy e
    rcases (h.2 x).2 with ⟨empty,_⟩ | ⟨_,na,nb⟩
    · exact hx.elim (empty 0) (empty 1)
    exact hy.elim (fun ha => na ⟨_,e,ha⟩) (fun hb => nb ⟨_,e,hb⟩)
  intro x hb
  rcases (h.2 x).2 with ⟨_,ha⟩ | ⟨_,_,nb⟩
  · exact ha
  exact False.elim (nb hb)

/-- Does a source with membership i have the specified bit on j? -/
def fourDisjointBit (R : X → X → Prop) (P : Fin 4 → X → Prop) (i j : Fin 4) (p : Prop) :=
  ∃ x, P i x ∧ (reaches R (P j) x ↔ p)

/-- Exterior rows with specified bits on c, d and the mark. -/
def fourDisjointExterior (R : X → X → Prop) (P : Fin 4 → X → Prop)
    (c d : Fin 4) (v u p : Prop) :=
  ∃ x, (∀ i, ¬ P i x) ∧ (reaches R (P c) x ↔ v) ∧ (reaches R (P d) x ↔ u)
    ∧ (reaches R (P 1) x ↔ p)

/-- The second reserve has no full row. The exterior arguments denote
the two reserve bits and then the mark bit, in that order. -/
def kernelCase (bit : Fin 4 → Fin 4 → Prop → Prop)
    (ext : Prop → Prop → Prop → Prop) (c d : Fin 4) :=
  (∀ i, ¬ bit i c False) ∧ ¬ bit d d True ∧
  bit 0 d True ∧ bit c d True ∧ (∀ v u, ext True v u) ∧
  let a := bit 0 d False
  let z := bit c d False
  (a ∧ z) ∨ ((a ∨ z) ∧ bit 1 d True ∧
    (∀ v u, ext False v u ↔ ext False v True) ∧
    (ext False False True → ext False True True))

def fourDisjointPass (R : X → X → Prop) (P : Fin 4 → X → Prop) :=
  (internalData 0 1 R P ∧ internalPass 0 1 R P) ∨
  ∃ c d : Fin 4, ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)) ∧
    kernelCase (fourDisjointBit R P) (fourDisjointExterior R P c d) c d

theorem four_disjoint_data_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (data : fourDisjointData R P) : fourDisjointData D Q := by
  constructor
  · intro i
    obtain ⟨x,h⟩ := data.1 i
    obtain ⟨y,e⟩ := toD x
    exact ⟨y,((reserve_record_eq e).1 i).mp h⟩
  intro y
  obtain ⟨x,e⟩ := toR y
  obtain ⟨mem,hit⟩ := reserve_record_eq e
  simpa only [mem,hit] using data.2 x

theorem four_disjoint_bit_transfer (toD : reserveIncluded R P D Q) {i j : Fin 4} {p : Prop}
    (b : fourDisjointBit R P i j p) : fourDisjointBit D Q i j p := by
  obtain ⟨x,h⟩ := b
  obtain ⟨y,e⟩ := toD x
  obtain ⟨mem,hit⟩ := reserve_record_eq e
  exact ⟨y,by simpa only [mem,hit] using h⟩

theorem four_disjoint_ext_transfer (toD : reserveIncluded R P D Q) {c d : Fin 4} {v u p : Prop}
    (h : fourDisjointExterior R P c d v u p) : fourDisjointExterior D Q c d v u p := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,e⟩ := toD x
  obtain ⟨mem,hit⟩ := reserve_record_eq e
  exact ⟨y,by simpa only [mem,hit] using hx⟩

theorem four_disjoint_pass_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (pass : fourDisjointPass R P) : fourDisjointPass D Q := by
  rcases pass with ⟨data,old⟩ | ⟨c,d,h,k⟩
  · exact Or.inl ⟨internal_data_transfer toD toR data,internal_pass_transfer toD toR old⟩
  have bit : fourDisjointBit R P = fourDisjointBit D Q := by
    funext i j p
    exact propext ⟨four_disjoint_bit_transfer toD,four_disjoint_bit_transfer toR⟩
  have ext : fourDisjointExterior R P c d = fourDisjointExterior D Q c d := by
    funext v u p
    exact propext ⟨four_disjoint_ext_transfer toD,four_disjoint_ext_transfer toR⟩
  exact Or.inr ⟨c,d,h,by rw [← bit,← ext]; exact k⟩

def fourDisjointNecessity :=
  fairLimit (fun _ R => ∀ P, fourDisjointData R P → fourDisjointPass R P)

def fourDisjointTargets :=
  ∀ n (R : Fin n → Fin n → Prop) P, fourDisjointData R P → fourDisjointPass R P →
    (∀ x y, P 1 x → P 1 y → x = y) →
    ∀ l, ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin 4 → Fin k → Prop),
      positiveImage D ∧ reserveCopies 1 R P D Q l

theorem four_disjoint_capacity (necessary : fourDisjointNecessity)
    (targets : fourDisjointTargets) : capacityPrinciple fourDisjointTests := by
  intro l
  refine fairTypical.mono
    (P := fun _ R => markCapacity R ∧ ∀ P, fourDisjointData R P → fourDisjointPass R P)
    (Q := fun n R => ∀ P, fourDisjointTests n R P → supplies R P l)
    (fairTypical.meet (P := fun _ R => markCapacity R)
      (Q := fun _ R => ∀ P, fourDisjointData R P → fourDisjointPass R P)
      fair_mark_capacity necessary) ?_
  intro n R h P hp
  have unique := four_disjoint_unique_mark h.1 hp
  obtain ⟨k,D,Q,pos,copies⟩ := targets n R P hp (h.2 P hp) unique l
  exact reserve_copies_supply unique pos copies

noncomputable def fourDisjointCondition (T : Fin 4 → Formula) :=
  let blank := maskFormula T (fun _ => False)
  conj (allIndices (fun i => somewhere (T i)))
    (globalBox (conj (allIndices (fun j => impliesHere (T j) (maskFormula T (fun i => i = j))))
      (levelOr (conj blank (dia (T 0)))
        (conj (neg blank) (conj (neg (dia (T 0))) (neg (dia (T 1))))))))

noncomputable def fourDisjointGuard (T : Fin 4 → Formula) (f : Formula) :=
  impliesHere (fourDisjointCondition T) f

theorem four_disjoint_condition_iff (R : X → X → Prop)
    (V : Nat → X → Prop) (x : X) (T : Fin 4 → Formula) :
    holds R V (fourDisjointCondition T) x ↔ fourDisjointData R (fun i => holds R V (T i)) := by
  simp only [fourDisjointCondition,holds,all_indices_iff,somewhere_iff,implies_here_iff,
    level_or_iff,mask_formula_iff,iff_false,fourDisjointData,reaches]

variable {T : Fin 4 → Formula} {f : Formula}

theorem four_disjoint_guard_tests (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    testsIn T (fourDisjointGuard T f) := by
  have blank := mask_formula_tests (T := T) (U := T) (fun _ => False) closed
  have all := tests_all_indices (T := T) (f := fun i => somewhere (T i)) closed
  have own := tests_all_indices (T := T)
    (f := fun j => impliesHere (T j) (maskFormula T (fun i => i = j)))
    (fun j => ⟨closed j,mask_formula_tests _ closed⟩)
  exact ⟨⟨all,own,⟨blank,⟨0,rfl⟩,closed 0⟩,blank,⟨⟨0,rfl⟩,closed 0⟩,⟨1,rfl⟩,closed 1⟩,test⟩

theorem four_disjoint_guard_fmp (necessary : fourDisjointNecessity) (targets : fourDisjointTargets)
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (fourDisjointGuard T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (fourDisjointGuard T f) ∧ positiveImage D := by
  refine capacity_on_failures (four_disjoint_capacity necessary targets)
    (four_disjoint_guard_tests closed test) ?_ bad
  intro m D V x no
  apply (four_disjoint_condition_iff D V x T).mp
  exact (Classical.byContradiction no).1

def fourDisjointPresentation (T : Fin 4 → Formula) (f : Formula) :=
  ∃ k, k ≤ 2^(reserveParts T f).length ∧
    ∃ (D : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop) (z : Fin k),
      let Q := fun i => holds D W (T i)
      fourDisjointData D Q ∧ fourDisjointPass D Q ∧
      (∀ x y, Q 1 x → Q 1 y → x = y) ∧
      (∀ x y, D x y ↔ ∀ i, Q i y → reaches D (Q i) x) ∧ ¬ holds D W f z

theorem four_disjoint_failure_iff (necessary : fourDisjointNecessity) (targets : fourDisjointTargets)
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (fourDisjointGuard T f) ↔ fourDisjointPresentation T f := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro absent
    apply bad
    refine fairTypical.mono
      (P := fun _ R => markCapacity R ∧ ∀ P, fourDisjointData R P → fourDisjointPass R P)
      (Q := fun _ R => valid R (fourDisjointGuard T f))
      (fairTypical.meet (P := fun _ R => markCapacity R)
        (Q := fun _ R => ∀ P, fourDisjointData R P → fourDisjointPass R P)
        fair_mark_capacity necessary) ?_
    intro n R h V z
    apply (implies_here_iff _ _ _ _ _).mpr
    intro guard
    have data := (four_disjoint_condition_iff R V z T).mp guard
    apply Classical.byContradiction
    intro no
    obtain ⟨k,le,D,W,y,forward,back,rest⟩ :=
      reserve_filter_rows closed test (four_disjoint_unique_mark h.1 data) no
    exact absent ⟨k,le,D,W,y,four_disjoint_data_transfer forward back data,
      four_disjoint_pass_transfer forward back (h.2 _ data),rest⟩
  rintro ⟨n,_,R,V,z,data,pass,unique,_,no⟩ fair
  have bad : ¬ holds R V (fourDisjointGuard T f) z :=
    fun yes => no ((implies_here_iff _ _ _ _ _).mp yes ((four_disjoint_condition_iff R V z T).mpr data))
  obtain ⟨_,_,_,pos,copies⟩ := targets n R _ data pass unique (2^(parts (fourDisjointGuard T f)).length)
  obtain ⟨_,_,sat,fail,_⟩ := supplied_failure (four_disjoint_guard_tests closed test) V z bad
    (reserve_copies_supply unique pos copies)
  exact fail (sat _ fair)

end RandomKripke
