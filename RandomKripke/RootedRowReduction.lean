import RandomKripke.DepthThreeReduction

/-! A pointed support criterion for the unrestricted FMP. A positive
image need only keep one row and introduce no new rows. -/

namespace RandomKripke
open Formula

def rowBits : List Nat → List Formula
  | [] => []
  | i :: l => atom i :: dia (atom i) :: rowBits l

def observeSame {X Y : Type} (l : List Formula)
    (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (S : Y → Y → Prop) (W : Nat → Y → Prop) (y : Y) :=
  ∀ a ∈ l, holds R V a x ↔ holds S W a y

def imageRows (exactSet : Bool) (l : List Formula) : LabelledEvent :=
  fun _ R => ∀ V x,
    ∃ (k : Nat) (S : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop),
      positiveImage S ∧ (∃ y, observeSame l R V x S W y) ∧
      (∀ z, ∃ t, observeSame l R V t S W z) ∧
      (exactSet = true → ∀ t, ∃ z, observeSame l R V t S W z)

def rowProperty (exactSet : Bool) :=
  ∀ l, fairLimit (imageRows exactSet (rowBits l))

noncomputable def signBit (p : Formula → Prop) (a : Formula) : Formula := by
  classical
  exact if p a then a else neg a

noncomputable def describeBits (l : List Formula) (p : Formula → Prop) :=
  andOver (signBit p) l

noncomputable def observedPatterns (l : List Formula) :=
  (bitChoices l).map fun p => neg (globalBox (neg (describeBits l p)))

variable {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
  {V : Nat → X → Prop} {W : Nat → Y → Prop} {x : X} {y : Y}

theorem describe_iff {l : List Formula} {p : Formula → Prop} :
    holds R V (describeBits l p) x ↔ ∀ a ∈ l, p a ↔ holds R V a x := by
  rw [describeBits,and_over_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  by_cases e : p a
  · simp [signBit,e]
  simp [signBit,e,holds]

theorem pattern_transfer {l : List Formula}
    (same : observeSame (observedPatterns l) R V x S W y) (u : X) :
    ∃ v, observeSame l R V u S W v := by
  obtain ⟨p,hp,eq⟩ := bit_choices_cover l (fun a => holds R V a u)
  have mem : neg (globalBox (neg (describeBits l p))) ∈ observedPatterns l :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  have h := (same _ mem).mp (fun no => no u (describe_iff.mpr eq))
  obtain ⟨v,t⟩ := Classical.not_forall.mp h
  have yes : holds S W (describeBits l p) v := Classical.byContradiction t
  exact ⟨v,fun a ha => (eq a ha).symm.trans (describe_iff.mp yes a ha)⟩

theorem observations_from_patterns (l : List Formula)
    (crit : ∀ p, ¬ fairFormula (neg (describeBits l p)) →
      ∃ (m : Nat) (S : Fin m → Fin m → Prop), positiveImage S ∧ ¬ valid S (neg (describeBits l p))) :
    fairLimit (fun _ R => ∀ V x, ∃ (k : Nat) (D : Fin k → Fin k → Prop)
      (U : Nat → Fin k → Prop) (z : Fin k), positiveImage D ∧ observeSame l R V x D U z) := by
  let rule := fun p : Formula → Prop => neg (describeBits l p)
  let event : (Formula → Prop) → LabelledEvent :=
    fun p _ R => fairFormula (rule p) → valid R (rule p)
  have every (p) (_ : p ∈ bitChoices l) : fairLimit (event p) := by
    by_cases h : fairFormula (rule p)
    · exact fairTypical.mono (P := fun _ R => valid R (rule p)) (Q := event p) h
        (fun _ _ e _ => e)
    exact fairTypical.mono (P := fun _ R => twoSteps R) (Q := event p) fair_two_steps
      (fun _ _ _ e => False.elim (h e))
  refine fairTypical.mono (P := fun n R => ∀ p ∈ bitChoices l, event p n R)
    (Q := fun _ R => ∀ V x, ∃ (k : Nat) (D : Fin k → Fin k → Prop)
      (U : Nat → Fin k → Prop) (z : Fin k), positiveImage D ∧ observeSame l R V x D U z)
    (fair_all_list _ event every) ?_
  intro n G ok A w
  obtain ⟨p,hp,eq⟩ := bit_choices_cover l (fun a => holds G A a w)
  have bad : ¬ fairFormula (rule p) := fun e => ok p hp e A w (describe_iff.mpr eq)
  obtain ⟨k,D,pos,no⟩ := crit p bad
  obtain ⟨U,h⟩ := Classical.not_forall.mp no
  obtain ⟨z,hz⟩ := Classical.not_forall.mp h
  have yes : holds D U (describeBits l p) z := Classical.byContradiction hz
  exact ⟨k,D,U,z,pos,fun a ha => (eq a ha).symm.trans (describe_iff.mp yes a ha)⟩

theorem simultaneous_observations (crit : fixedImageCriterion) (l : List Formula) :
    fairLimit (fun _ R => ∀ V x, ∃ (k : Nat) (D : Fin k → Fin k → Prop)
      (U : Nat → Fin k → Prop) (z : Fin k), positiveImage D ∧ observeSame l R V x D U z) := by
  exact observations_from_patterns l (fun _ => crit _)

theorem full_rows_of_fmp (crit : fixedImageCriterion) (exactSet : Bool) :
    rowProperty exactSet := by
  intro l
  refine fairTypical.mono (Q := imageRows exactSet (rowBits l))
    (simultaneous_observations crit (observedPatterns (rowBits l))) ?_
  intro n G h A w
  obtain ⟨k,D,U,z,pos,eq⟩ := h A w
  have rev : observeSame (observedPatterns (rowBits l)) D U z G A w :=
    fun a ha => (eq a ha).symm
  refine ⟨k,D,U,pos,pattern_transfer eq w,?_,fun _ => pattern_transfer eq⟩
  intro i
  obtain ⟨j,hj⟩ := pattern_transfer rev i
  exact ⟨j,fun a ha => (hj a ha).symm⟩


def matrixLetters : Formula → List Nat
  | atom i => [i]
  | neg a | dia a | globalBox a => matrixLetters a
  | conj a b => matrixLetters a ++ matrixLetters b

theorem bit_members {i : Nat} {l : List Nat} (h : i ∈ l) :
    atom i ∈ rowBits l ∧ dia (atom i) ∈ rowBits l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with e | t
    · subst j
      simp [rowBits]
    obtain ⟨a,b⟩ := ih t
    simp [rowBits,a,b]

theorem matrix_agreement {l : List Nat} (same : observeSame (rowBits l) R V x S W y)
    {g : Formula} (mat : gateMatrix g) (incl : ∀ i ∈ matrixLetters g, i ∈ l) :
    holds R V g x ↔ holds S W g y := by
  induction g with
  | atom i => exact same _ (bit_members (incl i (by simp [matrixLetters]))).1
  | dia a =>
    obtain ⟨i,rfl⟩ := mat
    exact same _ (bit_members (incl i (by simp [matrixLetters]))).2
  | neg a ih => exact not_congr (ih mat incl)
  | conj a b ih jh =>
    exact and_congr (ih mat.1 (fun i hi => incl i (List.mem_append_left _ hi)))
      (jh mat.2 (fun i hi => incl i (List.mem_append_right _ hi)))
  | globalBox => exact False.elim mat

theorem matrix_of_rows {exactSet : Bool} (cover : rowProperty exactSet) :
    matrixProperty := by
  intro g i mat bad
  apply Classical.byContradiction
  intro no
  apply bad
  let l := i :: matrixLetters g
  have incl : ∀ j ∈ matrixLetters g, j ∈ l := fun _ h => List.mem_cons_of_mem _ h
  have mem : atom i ∈ rowBits l := (bit_members (show i ∈ l from List.mem_cons_self)).1
  apply fairTypical.mono (P := fun n G => twoSteps G ∧ imageRows exactSet (rowBits l) n G)
    (Q := fun _ G => valid G (matrixTest g i))
    (fairTypical.meet (P := fun _ G => twoSteps G) (Q := imageRows exactSet (rowBits l))
      fair_two_steps (cover l))
  intro n G h A w e
  obtain ⟨k,D,U,pos,⟨z,root⟩,back,_⟩ := h.2 A w
  have ds : twoSteps D := centre_two_steps
    (Classical.byContradiction fun c => pos (fair_noncentral_zero D c))
  have all := (everywhere_iff G A w false (fun _ => h.1) g).mp e.1
  have all' (v) : holds D U g v := by
    obtain ⟨u,same⟩ := back v
    exact (matrix_agreement same mat incl).mp (all u)
  have sat := (positive_image_iff D (Nat.zero_lt_of_lt z.isLt)).mp pos
  refine no ⟨k,D,fun a ha => sat a ha.2,?_⟩
  intro hv
  exact hv U z ⟨(everywhere_iff D U z false (fun _ => ds) g).mpr all',
    fun yes => e.2 ((root _ mem).mpr yes)⟩

/-- Each of the two finite row problems is equivalent to the unrestricted
finite model property, with or without a universal modality. -/
theorem fmp_iff_row_property (u exactSet : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ rowProperty exactSet := by
  constructor
  · exact fun h => full_rows_of_fmp ((almost_sure_fmp_iff u).mp h) exactSet
  exact fun h => (fmp_iff_matrix u).mpr (matrix_of_rows h)

theorem pointed_iff_full_rows : rowProperty false ↔ rowProperty true :=
  (fmp_iff_row_property false false).symm.trans (fmp_iff_row_property false true)


end RandomKripke
