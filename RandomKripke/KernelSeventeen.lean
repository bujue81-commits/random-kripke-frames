import RandomKripke.Stabilization
import RandomKripke.ReserveKernel
import RandomKripke.ReserveCriterion

/-! Five internal classes and twelve exterior profiles for the kernel example.
The finite separation and completion proofs are deterministic. Two recurrence
assertions isolate the probabilistic content of the minimum-order claim. -/
namespace RandomKripke

/-- In order, the five internal classes are U, A minus U, the mark, C, D.
The exterior indices encode a nonempty pair of core hits and two free bits. -/
def kernel17Edge (x y : Fin 17) : Bool :=
  if y.val ≥ 5 ∨ y.val = 3 then true
  else if x.val < 5 then decide (y.val = 4 ∧ 1 ≤ x.val ∧ x.val ≤ 3)
  else
    let m := x.val-5
    match y.val with
    | 0 => decide (m / 4 ≠ 1)
    | 1 => decide (m / 4 ≠ 0)
    | 2 => decide (m % 4 ≥ 2)
    | _ => decide (m % 2 = 1)

def kernel17 (x y : Fin 17) := kernel17Edge x y = true

def kernel17Label (i : Fin 4) (x : Fin 17) :=
  x.val < 5 ∧ (if x.val = 0 then 0 else x.val-1) = i.val

def kernel17Index (i : Fin 5) : Fin 17 := ⟨i.val,by omega⟩

def kernel17Profile (x : Fin 17) :=
  ((fun i : Fin 5 => x = kernel17Index i),fun i : Fin 5 => kernel17 x (kernel17Index i))

set_option maxHeartbeats 2000000 in
theorem kernel17_separate (x y : Fin 17) (same : kernel17Profile x = kernel17Profile y) :
    x = y := by
  have key : ∀ z w : Fin 17,
      (∀ i : Fin 5, z = kernel17Index i ↔ w = kernel17Index i) →
      (∀ i : Fin 5, kernel17Edge z (kernel17Index i) = kernel17Edge w (kernel17Index i)) →
      z = w := by decide
  refine key x y (fun i => Iff.of_eq (congrFun (congrArg Prod.fst same) i)) ?_
  intro i
  have e : kernel17Edge x (kernel17Index i) = true ↔ kernel17Edge y (kernel17Index i) = true :=
    Iff.of_eq (congrFun (congrArg Prod.snd same) i)
  simpa using Bool.eq_iff_iff.mpr e

variable {X Y : Type} {R : X → X → Prop} {P : Fin 4 → X → Prop}

def splitFive (R : X → X → Prop) (P : Fin 4 → X → Prop) (i : Fin 5) (x : X) :=
  match i.val with
  | 0 => P 0 x ∧ ¬ reaches R (P 3) x
  | 1 => P 0 x ∧ reaches R (P 3) x
  | 2 => P 1 x
  | 3 => P 2 x
  | _ => P 3 x

theorem kernel17_labels (i : Fin 5) (x : Fin 17) :
    splitFive kernel17 kernel17Label i x ↔ x = kernel17Index i := by
  have hit : ∀ z : Fin 17, reaches kernel17 (kernel17Label 3) z ↔ kernel17Edge z 4 = true := by
    intro z
    constructor
    · rintro ⟨u,hu,h⟩
      have eq : u = 4 := by
        unfold kernel17Label at h
        apply Fin.ext
        split at h <;> omega
      exact eq ▸ hu
    exact fun e => ⟨4,e,by unfold kernel17Label; decide⟩
  have cases5 : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  revert x
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    simp [splitFive,hit,kernel17Label,show (3 : Fin 5).val = 3 by rfl] <;> decide

/-- Exact support in the original four tests, without multiplicity demands. -/
def kernelTable (R : X → X → Prop) (P : Fin 4 → X → Prop) :=
  reserveIncluded R P kernel17 kernel17Label ∧ reserveIncluded kernel17 kernel17Label R P

def hasProfiles17 (R : X → X → Prop) (P : Fin 4 → X → Prop) :=
  ∀ i, ∃ x, reserveRecord R (splitFive R P) x = kernel17Profile i

theorem kernel17_size {m : Nat} {D : Fin m → Fin m → Prop} {Q : Fin 4 → Fin m → Prop}
    (all : hasProfiles17 D Q) : 17 ≤ m := by
  let f := fun i => Classical.choose (all i)
  have inj (i j) (eq : f i = f j) : i = j := by
    apply kernel17_separate
    exact (Classical.choose_spec (all i)).symm.trans
      ((congrArg (reserveRecord D (splitFive D Q)) eq).trans (Classical.choose_spec (all j)))
  have distinct : ((List.finRange 17).map f).Nodup :=
    List.Pairwise.map f (fun i j h e => h (inj i j e)) (List.nodup_finRange 17)
  have le := distinct.length_le_of_subset (l₂ := List.finRange m)
    (fun {_} _ => List.mem_finRange _)
  simpa using le

theorem kernel_profiles_image {D : Y → Y → Prop} {f : X → Y} {Q : Fin 4 → Y → Prop}
    (onto : mapsOnto R D f) (h : hasProfiles17 R (fun i x => Q i (f x))) :
    hasProfiles17 D Q := by
  have eq : splitFive R (fun i x => Q i (f x)) = fun i x => splitFive D Q i (f x) := by
    funext i x
    have e : reaches R (fun u => Q 3 (f u)) x ↔ reaches D (Q 3) (f x) := by
      constructor
      · rintro ⟨u,r,p⟩
        exact ⟨_,(onto.2 x _).mpr ⟨_,r,rfl⟩,p⟩
      rintro ⟨u,r,p⟩
      obtain ⟨v,e,rfl⟩ := (onto.2 x _).mp r
      exact ⟨v,e,p⟩
    simp only [splitFive,e]
  intro i
  obtain ⟨x,hx⟩ := h i
  rw [eq] at hx
  obtain ⟨y,hy⟩ := (reserve_pullback onto (splitFive D Q)).1 x
  exact ⟨y,hy.symm.trans hx⟩

def kernelProfileLaw :=
  fairLimit (fun _ R => ∀ P, kernelTable R P → hasProfiles17 R P)

theorem kernel_minimum {m : Nat} {D : Fin m → Fin m → Prop} {Q : Fin 4 → Fin m → Prop}
    (law : kernelProfileLaw) (pos : positiveImage D) (table : kernelTable D Q) : 17 ≤ m := by
  apply Classical.byContradiction
  intro small
  apply pos
  refine fairTypical.mono (P := fun _ R => ∀ P, kernelTable R P → hasProfiles17 R P)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R D f) law ?_
  rintro _ R good ⟨f,onto⟩
  obtain ⟨u,v⟩ := reserve_pullback onto Q
  apply small
  refine kernel17_size (kernel_profiles_image onto (Q := Q) (good _ ⟨?_,?_⟩))
  · intro x
    obtain ⟨y,e⟩ := u x
    obtain ⟨z,hz⟩ := table.1 y
    exact ⟨z,e.trans hz⟩
  intro z
  obtain ⟨y,e⟩ := table.2 z
  obtain ⟨x,hx⟩ := v y
  exact ⟨x,e.trans hx⟩

def kernelReady (R : X → X → Prop) (P : Fin 4 → X → Prop) (f : X → Fin 17) :=
  (∀ x, reserveRecord R (splitFive R P) x = kernel17Profile (f x)) ∧
  ∀ x i, 5 ≤ i.val → ∃ y, R x y ∧ f y = i

theorem kernel17_completion {f : X → Fin 17} (ready : kernelReady R P f)
    (all : hasProfiles17 R P) : mapsOnto R kernel17 f := by
  constructor
  · intro i
    obtain ⟨x,e⟩ := all i
    exact ⟨x,kernel17_separate _ _ ((ready.1 x).symm.trans e)⟩
  intro x i
  by_cases h : 5 ≤ i.val
  · exact iff_of_true (by simp [kernel17,kernel17Edge,h]) (ready.2 x i h)
  let j : Fin 5 := ⟨i.val,by omega⟩
  have hit : reaches R (splitFive R P j) x = kernel17 (f x) i :=
    congrFun (congrArg Prod.snd (ready.1 x)) j
  have mem (y) : splitFive R P j y = (f y = i) :=
    congrFun (congrArg Prod.fst (ready.1 y)) j
  rw [← hit]
  simp only [reaches,mem]

/-- Non-vanishing probability of the sample partition constructed in the note. -/
def kernelReadyLaw :=
  ¬ fairLimit (fun _ R => ¬ ∃ P f, kernelReady R P f ∧ hasProfiles17 R P)

theorem kernel17_positive (law : kernelReadyLaw) : positiveImage kernel17 := by
  intro zero
  apply law
  refine fairTypical.mono (P := fun _ R => ¬ ∃ f, mapsOnto R kernel17 f)
    (Q := fun _ R => ¬ ∃ P f, kernelReady R P f ∧ hasProfiles17 R P) zero ?_
  rintro _ _ no ⟨_,f,h,all⟩
  exact no ⟨f,kernel17_completion h all⟩

theorem kernel17_sharp (low : kernelProfileLaw) (high : kernelReadyLaw) :
    positiveImage kernel17 ∧ kernelTable kernel17 kernel17Label ∧
    ∀ m (D : Fin m → Fin m → Prop) Q, positiveImage D → kernelTable D Q → 17 ≤ m :=
  ⟨kernel17_positive high,⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩⟩,
    fun _ _ _ pos data => kernel_minimum low pos data⟩

open Formula

noncomputable def kernelRowFormula (z : Fin 17) :=
  let r := reserveRecord kernel17 kernel17Label z
  conj (maskFormula (fun i : Fin 4 => atom i.val) r.1)
    (maskFormula (fun i : Fin 4 => dia (atom i.val)) r.2)

noncomputable def kernelTableFormula :=
  conj (globalBox (neg (allIndices (fun z => neg (kernelRowFormula z)))))
    (allIndices (fun z => somewhere (kernelRowFormula z)))

noncomputable def kernelExclusion := neg kernelTableFormula

theorem kernel_row_formula_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X) (z : Fin 17) :
    holds R V (kernelRowFormula z) x ↔
    reserveRecord R (fun i : Fin 4 => V i.val) x = reserveRecord kernel17 kernel17Label z := by
  rw [kernelRowFormula,holds,mask_formula_iff,mask_formula_iff]
  constructor
  · rintro ⟨own,hit⟩
    exact Prod.ext (funext fun i => propext (own i)) (funext fun i => propext (hit i))
  intro eq
  obtain ⟨own,hit⟩ := reserve_record_eq eq
  exact ⟨fun i => Iff.of_eq (own i),fun i => Iff.of_eq (hit i)⟩

theorem kernel_table_formula_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X) :
    holds R V kernelTableFormula x ↔ kernelTable R (fun i => V i.val) := by
  simp only [kernelTableFormula,holds,all_indices_iff,somewhere_iff,kernel_row_formula_iff,
    Classical.not_forall,Classical.not_not,kernelTable,reserveIncluded]
  exact and_congr Iff.rfl (forall_congr' fun i => exists_congr fun y => eq_comm)

theorem kernel17_counterexample : ¬ valid kernel17 kernelExclusion := by
  let V (j : Nat) := if h : j < 4 then kernel17Label ⟨j,h⟩ else fun _ => False
  have e : (fun i : Fin 4 => V i.val) = kernel17Label := by
    funext i
    simp [V,i.isLt]
  intro val
  apply val V 0
  apply (kernel_table_formula_iff kernel17 V 0).mpr
  rw [e]
  exact ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩⟩

theorem kernel_formula_sharp (low : kernelProfileLaw) (high : kernelReadyLaw) :
    ¬ fairFormula kernelExclusion ∧ validatesTheory kernel17 fairFormula ∧
    ¬ valid kernel17 kernelExclusion ∧
    ∀ m (D : Fin m → Fin m → Prop), validatesTheory D fairFormula →
      ¬ valid D kernelExclusion → 17 ≤ m := by
  have sat := (positive_image_iff kernel17 (by decide)).mp (kernel17_positive high)
  refine ⟨fun h => kernel17_counterexample (sat _ h),sat,kernel17_counterexample,?_⟩
  intro m D theory no
  obtain ⟨V,bad⟩ := Classical.not_forall.mp no
  obtain ⟨x,hx⟩ := Classical.not_forall.mp bad
  have table := (kernel_table_formula_iff D V x).mp (Classical.byContradiction hx)
  exact kernel_minimum low
    ((positive_image_iff D (Nat.zero_lt_of_lt x.isLt)).mpr theory) table

/-- Sharp threshold in the general sample-only criterion. The two laws are
the same probabilistic inputs as in the positive-image formulation. -/
theorem kernel_refinement_threshold (low : kernelProfileLaw) (high : kernelReadyLaw) (m : Nat) :
    (¬ fairLimit (fun n R => ¬ refinedFailure kernelExclusion m n R)) ↔ 17 ≤ m := by
  rw [← bounded_refutation_iff]
  constructor
  · rintro ⟨k,le,T,pos,bad⟩
    have nonempty : 0 < k := by
      obtain ⟨_,fail⟩ := Classical.not_forall.mp bad
      obtain ⟨x,_⟩ := Classical.not_forall.mp fail
      exact Nat.zero_lt_of_lt x.isLt
    have sat := (positive_image_iff T nonempty).mp pos
    exact Nat.le_trans ((kernel_formula_sharp low high).2.2.2 _ _ sat bad) le
  exact fun h => ⟨17,h,kernel17,kernel17_positive high,kernel17_counterexample⟩

end RandomKripke
