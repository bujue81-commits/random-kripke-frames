import RandomKripke.PhaseSeparation

/-! An unconditional obstruction to Craig interpolation with one common
letter. The two basic sides both have depth two. The separating formula,
if it existed, could have any depth and could use the universal box. -/

namespace RandomKripke
open Formula

def craigArrow (a b : Formula) := neg (conj a (neg b))

theorem craig_arrow_iff {X : Type} {R : X → X → Prop} {V : Nat → X → Prop}
    {a b : Formula} {x : X} :
    holds R V (craigArrow a b) x ↔ (holds R V a x → holds R V b x) := by
  simp [craigArrow,holds]

def sharedLetter (a b : Formula) (i : Nat) :=
  atom i ∈ parts a ∧ atom i ∈ parts b

def interpolates (a b i : Formula) :=
  lettersIn (sharedLetter a b) i ∧ fairFormula (craigArrow a i) ∧
    fairFormula (craigArrow i b)

def craigProperty (u : Bool) :=
  ∀ a b, inFragment u a → inFragment u b → (∃ j, sharedLetter a b j) →
    fairFormula (craigArrow a b) → ∃ i, inFragment u i ∧ interpolates a b i

/-- Two successors respectively avoid the two private halves of c. -/
def splitAvoid (c : Formula) (j : Nat) :=
  conj (dia (neg (dia (conj c (neg (atom j))))))
       (dia (neg (dia (conj c (atom j)))))

def craigLeft := splitAvoid (neg (atom 0)) 1
def craigRight := neg (splitAvoid (atom 0) 2)

theorem craig_syntax (u : Bool) :
    inFragment u craigLeft ∧ inFragment u craigRight ∧
    localDepth craigLeft = 2 ∧ localDepth craigRight = 2 ∧
    ∀ j, sharedLetter craigLeft craigRight j ↔ j = 0 := by
  simp [craigLeft,craigRight,splitAvoid,inFragment,localDepth,sharedLetter,parts]
  intro j
  omega

/-- Four successors of a common point have a common successor. Repetitions
are allowed. This is the exact frame condition of the implication. -/
def fourBelow {X : Type} (R : X → X → Prop) :=
  ∀ x i j k l, R x i → R x j → R x k → R x l →
    ∃ z, R i z ∧ R j z ∧ R k z ∧ R l z

theorem craig_correspondence {X : Type} (R : X → X → Prop) :
    valid R (craigArrow craigLeft craigRight) ↔ fourBelow R := by
  constructor
  · intro h x i j k l ei ej ek el
    apply Classical.byContradiction
    intro no
    let V := fun (t : Nat) z => if t = 0 then R i z ∧ R j z
      else if t = 1 then R i z else R k z
    have left : holds R V craigLeft x := by
      refine ⟨⟨i,ei,?_⟩,⟨j,ej,?_⟩⟩
      · rintro ⟨z,e,_,bad⟩
        exact bad e
      · rintro ⟨z,e,bad,a⟩
        exact bad ⟨a,e⟩
    apply craig_arrow_iff.mp (h V x) left
    refine ⟨⟨k,ek,?_⟩,⟨l,el,?_⟩⟩
    · rintro ⟨z,e,_,bad⟩
      exact bad e
    · rintro ⟨z,e,a,b⟩
      exact no ⟨z,a.1,a.2,b,e⟩
  intro h V x
  apply craig_arrow_iff.mpr
  rintro ⟨⟨i,ei,hi⟩,⟨j,ej,hj⟩⟩ ⟨⟨k,ek,hk⟩,⟨l,el,hl⟩⟩
  obtain ⟨z,u,v,w,t⟩ := h x i j k l ei ej ek el
  by_cases p : V 0 z
  · by_cases q : V 2 z
    · exact hl ⟨z,t,p,q⟩
    · exact hk ⟨z,w,p,q⟩
  · by_cases q : V 1 z
    · exact hj ⟨z,v,p,q⟩
    · exact hi ⟨z,u,p,q⟩

theorem craig_valid : fairFormula (craigArrow craigLeft craigRight) := by
  apply fair_base_validity bit_frame_extensions
  apply (craig_correspondence _).mpr
  intro _ i j k l _ _ _ _
  obtain ⟨z,_,_,hz⟩ := bit_frame_extensions (i+j+k+l+1)
    (fun _ => True) (fun _ => True) True
  have edge (t) (h : t < i+j+k+l+1) := (hz t h).1.mpr trivial
  exact ⟨z,edge i (by omega),edge j (by omega),edge k (by omega),edge l (by omega)⟩

variable {X Y : Type}

def seesBoth (R : X → X → Prop) (V : Nat → X → Prop) :=
  ∀ x, (∃ y, R x y ∧ V 0 y) ∧ (∃ y, R x y ∧ ¬ V 0 y)

theorem both_match {R : X → X → Prop} {V : Nat → X → Prop}
    (both : seesBoth R V) (x : X) (p : Prop) : ∃ y, R x y ∧ (V 0 y ↔ p) := by
  by_cases h : p
  · obtain ⟨y,e,t⟩ := (both x).1
    exact ⟨y,e,iff_of_true t h⟩
  · obtain ⟨y,e,t⟩ := (both x).2
    exact ⟨y,e,iff_of_false t h⟩

/-- The shared reduct maps onto the complete two-colour frame. -/
theorem both_agree {R : X → X → Prop} {S : Y → Y → Prop}
    {V : Nat → X → Prop} {W : Nat → Y → Prop}
    (v : seesBoth R V) (w : seesBoth S W)
    {a : Formula} (only : lettersIn (fun j => j = 0) a) (x : X) (y : Y)
    (same : V 0 x ↔ W 0 y) : holds R V a x ↔ holds S W a y := by
  induction a generalizing x y with
  | atom j =>
    change j = 0 at only
    subst j
    exact same
  | neg a ih => exact not_congr (ih only x y same)
  | conj a b ih jh => exact and_congr (ih only.1 x y same) (jh only.2 x y same)
  | dia a ih =>
    constructor
    · rintro ⟨z,_,yes⟩
      obtain ⟨t,e,h⟩ := both_match w y (V 0 z)
      exact ⟨t,e,(ih only z t h.symm).mp yes⟩
    · rintro ⟨t,_,yes⟩
      obtain ⟨z,e,h⟩ := both_match v x (W 0 t)
      exact ⟨z,e,(ih only z t h).mpr yes⟩
  | globalBox a ih =>
    constructor
    · intro all t
      obtain ⟨z,_,h⟩ := both_match v x (W 0 t)
      exact (ih only z t h).mp (all z)
    · intro all z
      obtain ⟨t,_,h⟩ := both_match w y (V 0 z)
      exact (ih only z t h.symm).mpr (all t)

def craigOld : Fin 2 → Fin 2 → Prop := fun _ _ => False
abbrev craigFrame := profileFrame craigOld
def commonHit (z : ProfilePoint 2) := craigFrame (.inl 0) z ∧ craigFrame (.inl 1) z
def craigCell (I : Fin 2 → Prop) : ProfilePoint 2 := .inr (I,fun _ => True)

def leftColour (j : Nat) (z : ProfilePoint 2) :=
  if j = 0 then commonHit z else craigFrame (.inl 0) z

def rightColour (j : Nat) (z : ProfilePoint 2) :=
  if j = 0 then ¬ commonHit z else craigFrame (.inl 0) z

theorem left_both : seesBoth craigFrame leftColour := by
  intro x
  constructor
  · refine ⟨craigCell (fun _ => True),?_,trivial,trivial⟩
    cases x <;> trivial
  · cases x with
    | inl i =>
      refine ⟨craigCell (fun j => j = i),rfl,?_⟩
      rintro ⟨h0,h1⟩
      exact (by decide : (0 : Fin 2) ≠ 1) (Eq.trans h0 (Eq.symm h1))
    | inr b => exact ⟨craigCell (fun _ => False),trivial,fun h => h.1⟩

theorem right_both : seesBoth craigFrame rightColour := by
  intro x
  obtain ⟨⟨y,e,h⟩,t⟩ := left_both x
  exact ⟨t,y,e,fun no => no h⟩

theorem left_witness : holds craigFrame leftColour craigLeft (craigCell (fun _ => True)) := by
  refine ⟨⟨.inl 0,trivial,?_⟩,⟨.inl 1,trivial,?_⟩⟩
  · rintro ⟨z,e,_,no⟩
    exact no e
  · rintro ⟨z,e,no,h⟩
    exact no ⟨h,e⟩

theorem right_witness :
    ¬ holds craigFrame rightColour craigRight (craigCell (fun _ => False)) := by
  intro no
  apply no
  refine ⟨⟨.inl 0,trivial,?_⟩,⟨.inl 1,trivial,?_⟩⟩
  · rintro ⟨z,e,_,bad⟩
    exact bad e
  · rintro ⟨z,e,bad,h⟩
    exact bad ⟨h,e⟩

theorem craig_no_interpolant : ¬ ∃ i, interpolates craigLeft craigRight i := by
  rintro ⟨i,only,left,right⟩
  have alphabet : sharedLetter craigLeft craigRight = (fun j => j = 0) :=
    funext fun j => propext ((craig_syntax true).2.2.2.2 j)
  rw [alphabet] at only
  have eq := both_agree left_both right_both only (craigCell (fun _ => True))
    (craigCell (fun _ => False)) (iff_of_true ⟨trivial,trivial⟩ (fun h => h.1))
  have yes := craig_arrow_iff.mp (profile_valid craigOld left leftColour _) left_witness
  exact right_witness (craig_arrow_iff.mp (profile_valid craigOld right rightColour _) (eq.mp yes))

theorem no_craig_property (u : Bool) : ¬ craigProperty u := by
  intro property
  obtain ⟨a,b,_,_,shared⟩ := craig_syntax u
  obtain ⟨i,_,yes⟩ := property _ _ a b ⟨0,(shared 0).mpr rfl⟩ craig_valid
  exact craig_no_interpolant ⟨i,yes⟩

end RandomKripke
