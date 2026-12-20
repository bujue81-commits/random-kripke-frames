import RandomKripke.AlmostSureFMP

/-! Count the classes of a valuation after iterating the successor-set
refinement. The bound and the number of rounds can be taken equal. -/
namespace RandomKripke
open Formula

variable {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
  {V : Nat → X → Prop} {m n : Nat}

/-- Keep the previous colour and record exactly which colours are hit. -/
def StageColour : Nat → Type
  | 0 => Nat → Prop
  | d+1 => StageColour d × (StageColour d → Prop)

def refineColour (R : X → X → Prop) (V : Nat → X → Prop) :
    (d : Nat) → X → StageColour d
  | 0, x => fun p => V p x
  | d+1, x => (refineColour R V d x, fun c => ∃ y, R x y ∧ refineColour R V d y = c)

def colourBound (R : X → X → Prop) (V : Nat → X → Prop) (d m : Nat) :=
  ∀ l : List X, l.Pairwise (fun x y => refineColour R V d x ≠ refineColour R V d y) →
    l.length ≤ m

theorem refine_previous {d : Nat} {x y : X}
    (eq : refineColour R V (d+1) x = refineColour R V (d+1) y) :
    refineColour R V d x = refineColour R V d y := by
  rw [refineColour,refineColour] at eq
  exact congrArg Prod.fst eq

theorem refine_atoms {d : Nat} {x y : X}
    (eq : refineColour R V d x = refineColour R V d y) (p : Nat) :
    V p x = V p y := by
  induction d with
  | zero => exact congrFun eq p
  | succ d ih => exact ih (refine_previous eq)

theorem refine_hits {d : Nat} {x y : X}
    (eq : refineColour R V (d+1) x = refineColour R V (d+1) y) (c : StageColour d) :
    (∃ z, R x z ∧ refineColour R V d z = c) ↔
    (∃ z, R y z ∧ refineColour R V d z = c) := by
  rw [refineColour,refineColour] at eq
  exact Iff.of_eq (congrFun (congrArg Prod.snd eq) c)

theorem refine_pullback {f : X → Y} (hf : mapsOnto R S f) (W : Nat → Y → Prop)
    (d : Nat) (x : X) :
    refineColour R (fun p y => W p (f y)) d x = refineColour S W d (f x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [refineColour,refineColour,ih]
    apply congrArg (Prod.mk _)
    funext c
    apply propext
    constructor
    · rintro ⟨y,e,h⟩
      exact ⟨f y,(hf.2 _ _).mpr ⟨y,e,rfl⟩,(ih y).symm.trans h⟩
    rintro ⟨z,e,h⟩
    obtain ⟨y,t,rfl⟩ := (hf.2 _ _).mp e
    exact ⟨y,t,(ih y).trans h⟩

theorem colour_bound_image {T : Fin n → Fin n → Prop} {f : X → Fin n}
    (hf : mapsOnto R T f) (W : Nat → Fin n → Prop) (d : Nat) :
    colourBound R (fun p y => W p (f y)) d n := by
  intro l diff
  have unique : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply diff.imp
    intro x y ne eq
    exact ne (by rw [refine_pullback hf,refine_pullback hf,eq])
  have h := unique.length_le_of_subset (l₂ := List.finRange n)
    (fun i _ => List.mem_finRange i)
  simpa using h

/-- At depth d keep d+1 distinct representatives. If they fail to cover
the next round, one more representative can be added at that round. -/
theorem refinement_cover (z : X) (h : colourBound R V m m) :
    ∃ (d : Nat) (l : List X), d < m ∧ l.length ≤ m ∧
      l.Pairwise (fun x y => refineColour R V d x ≠ refineColour R V d y) ∧
      ∀ x, ∃ i : Fin l.length, refineColour R V (d+1) x = refineColour R V (d+1) (l.get i) := by
  apply Classical.byContradiction
  intro no
  have grow (d : Nat) (le : d ≤ m) : ∃ l : List X, l.length = d+1 ∧
      l.Pairwise (fun x y => refineColour R V d x ≠ refineColour R V d y) := by
    induction d with
    | zero => exact ⟨[z],rfl,by simp⟩
    | succ d ih =>
      obtain ⟨l,len,diff⟩ := ih (by omega)
      have miss := Classical.not_forall.mp (fun all => no ⟨d,l,le,len ▸ le,diff,all⟩)
      obtain ⟨x,hx⟩ := miss
      refine ⟨x::l,by simp [len],List.pairwise_cons.mpr ⟨?_,?_⟩⟩
      · intro y mem eq
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
        exact hx ⟨i,eq⟩
      exact diff.imp (fun ne eq => ne (refine_previous eq))
  obtain ⟨l,len,diff⟩ := grow m (Nat.le_refl _)
  have := h l diff
  omega

def colourStable (R : X → X → Prop) (V : Nat → X → Prop) (d : Nat) :=
  ∀ x y, refineColour R V d x = refineColour R V d y →
    refineColour R V (d+1) x = refineColour R V (d+1) y

/-- A stable cover gives a bounded morphism preserving the whole valuation. -/
theorem refinement_quotient (z : X) (h : colourBound R V m m) :
    ∃ k, k ≤ m ∧ ∃ (T : Fin k → Fin k → Prop) (f : X → Fin k) (W : Nat → Fin k → Prop),
      mapsOnto R T f ∧ V = (fun p x => W p (f x)) ∧ ∃ d, d < m ∧ colourStable R V d := by
  obtain ⟨d,l,lt,le,diff,all⟩ := refinement_cover z h
  let f := fun x => Classical.choose (all x)
  have rep (x) : refineColour R V (d+1) x = refineColour R V (d+1) (l.get (f x)) :=
    Classical.choose_spec (all x)
  have unique (i j : Fin l.length)
      (eq : refineColour R V d (l.get i) = refineColour R V d (l.get j)) : i = j := by
    apply Fin.ext
    have a : ¬ i.val < j.val := fun lt =>
      List.pairwise_iff_getElem.mp diff _ _ i.isLt j.isLt lt eq
    have b : ¬ j.val < i.val := fun lt =>
      List.pairwise_iff_getElem.mp diff _ _ j.isLt i.isLt lt eq.symm
    omega
  have same (x) (i : Fin l.length) :
      f x = i ↔ refineColour R V d x = refineColour R V d (l.get i) := by
    constructor
    · rintro rfl
      exact refine_previous (rep x)
    exact fun eq => unique _ _ ((refine_previous (rep x)).symm.trans eq)
  let T := fun i j => ∃ y, R (l.get i) y ∧ refineColour R V d y = refineColour R V d (l.get j)
  refine ⟨l.length,le,T,f,fun p i => V p (l.get i),⟨?_,?_⟩,?_,d,lt,?_⟩
  · exact fun i => ⟨l.get i,(same _ _).mpr rfl⟩
  · intro x j
    change (∃ y, R (l.get (f x)) y ∧ _) ↔ _
    rw [← refine_hits (rep x) (refineColour R V d (l.get j))]
    exact exists_congr (fun y => and_congr Iff.rfl (same y j).symm)
  · funext p x
    exact refine_atoms (rep x) p
  intro x y eq
  have e : f x = f y := (same x _).mpr (eq.trans (refine_previous (rep y)))
  exact (rep x).trans (by rw [e,← rep y])

/-- The condition uses the original sample only, without a target frame. -/
def refinedFailure (a : Formula) (m : Nat) : LabelledEvent :=
  fun _ R => ∃ V x, ¬ holds R V a x ∧ colourBound R V m m

theorem refined_failure_iff (a : Formula) (m : Nat) (R : Fin n → Fin n → Prop) :
    refinedFailure a m n R ↔ ¬ smallImagesAgree a m n R := by
  constructor
  · rintro ⟨V,x,bad,h⟩ agree
    obtain ⟨k,le,T,f,W,hf,rfl,_⟩ := refinement_quotient x h
    exact bad ((pullback hf W a x).mpr (agree k le T ⟨f,hf⟩ W _))
  intro no
  apply Classical.byContradiction
  intro none
  apply no
  rintro k le T ⟨f,hf⟩ W i
  obtain ⟨x,rfl⟩ := hf.1 i
  apply Classical.byContradiction
  intro bad
  exact none ⟨_,x,fun h => bad ((pullback hf W a x).mp h),
    fun l diff => Nat.le_trans (colour_bound_image hf W m l diff) le⟩

/-- This is an exact order criterion, including m = 0. -/
theorem bounded_refutation_iff (a : Formula) (m : Nat) :
    (∃ k, k ≤ m ∧ ∃ T : Fin k → Fin k → Prop, positiveImage T ∧ ¬ valid T a) ↔
      ¬ fairLimit (fun n R => ¬ refinedFailure a m n R) := by
  constructor
  · rintro ⟨k,le,T,pos,bad⟩ lim
    apply pos
    apply fairTypical.mono (P := fun n R => ¬ refinedFailure a m n R)
      (Q := fun _ R => ¬ ∃ f, mapsOnto R T f) lim
    intro n R no onto
    exact no ((refined_failure_iff a m R).mpr (fun h => bad (h k le T onto)))
  intro nonzero
  apply Classical.byContradiction
  intro none
  have lim := bounded_images_limit a m (fun k le T pos =>
    Classical.byContradiction (fun bad => none ⟨k,le,T,pos,bad⟩))
  apply nonzero
  apply fairTypical.mono (P := smallImagesAgree a m)
    (Q := fun n R => ¬ refinedFailure a m n R) lim
  exact fun n R h fail => (refined_failure_iff a m R).mp fail h

theorem fmp_refinement_iff (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, ¬ fairFormula a → ∃ m, ¬ fairLimit (fun n R => ¬ refinedFailure a m n R) := by
  rw [almost_sure_fmp_iff]
  constructor
  · intro crit a ha
    obtain ⟨m,T,pos,bad⟩ := crit a ha
    exact ⟨m,(bounded_refutation_iff a m).mp ⟨m,Nat.le_refl _,T,pos,bad⟩⟩
  intro crit a ha
  obtain ⟨m,hm⟩ := crit a ha
  obtain ⟨k,_,T,h⟩ := (bounded_refutation_iff a m).mpr hm
  exact ⟨k,T,h⟩

end RandomKripke
