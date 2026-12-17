import RandomKripke.CentredFiltration

/-! The full almost sure logic has finite counterframes for all basic
non-theorems of modal depth at most two. The countable random logic
already agrees at that depth. Global tests of depth zero are allowed. -/

namespace RandomKripke
open Formula

def shallow (d : Nat) : Formula → Prop
  | atom _ => True
  | neg a => shallow d a
  | conj a b => shallow d a ∧ shallow d b
  | dia a => 0 < d ∧ shallow (d-1) a
  | globalBox a => shallow 0 a

def localDepth : Formula → Nat
  | atom _ => 0
  | neg a | globalBox a => localDepth a
  | conj a b => max (localDepth a) (localDepth b)
  | dia a => localDepth a + 1

theorem shallow_basic {a : Formula} (ha : inFragment false a) (d : Nat)
    (le : localDepth a ≤ d) : shallow d a := by
  induction a generalizing d with
  | atom => trivial
  | neg _ ih => exact ih ha d le
  | conj a b ih jh =>
    rw [localDepth] at le
    exact ⟨ih ha.1 d (by omega),jh ha.2 d (by omega)⟩
  | dia a ih =>
    rw [localDepth] at le
    exact ⟨by omega,ih ha _ (by omega)⟩
  | globalBox => exact False.elim (Bool.false_ne_true ha.1)

variable {m : Nat}

def hiddenCell (i : Fin m) : Boundary m := (fun _ => False,fun j => i = j)

open Classical in
noncomputable def paint (c : Fin m) : ProfilePoint m → Fin m
  | .inl i => i
  | .inr p => if h : ∃ i, hiddenCell i = p then Classical.choose h else c

theorem hidden_paint (c i : Fin m) : paint c (.inr (hiddenCell i)) = i := by
  have h : ∃ j, hiddenCell j = hiddenCell i := ⟨i,rfl⟩
  rw [paint,dite_eq_left h]
  have e := congrArg Prod.snd (Classical.choose_spec h)
  exact (congrFun e i).to_iff.mpr rfl

theorem seen_paint (c i : Fin m) (p : Boundary m) (h : p.1 i) :
    paint c (.inr p) = c := by
  have none : ¬ ∃ j, hiddenCell j = p := by
    rintro ⟨j,rfl⟩
    exact h
  rw [paint,dite_eq_right none]

def suitable (c : Fin m) (d : Nat) : ProfilePoint m → Prop
  | .inl _ => True
  | .inr p => d = 0 ∨ (d = 1 ∧ paint c (.inr p) = c)

theorem profile_truth {S : Fin m → Fin m → Prop} {c : Fin m}
    (hc : ∀ i, S i c ∧ S c i) (V : Nat → Fin m → Prop)
    (a : Formula) (d : Nat) (le : d ≤ 2) (ha : shallow d a) (x : ProfilePoint m)
    (ok : suitable c d x) :
    holds (profileFrame S) (fun j y => V j (paint c y)) a x ↔ holds S V a (paint c x) := by
  induction a generalizing d x with
  | atom => exact Iff.rfl
  | neg _ ih => exact not_congr (ih d le ha x ok)
  | conj _ _ ih jh => exact and_congr (ih d le ha.1 x ok) (jh d le ha.2 x ok)
  | globalBox a ih =>
    constructor
    · exact fun h i => (ih 0 (by decide) ha (.inl i) trivial).mp (h _)
    · intro h y
      apply (ih 0 (by decide) ha y ?_).mpr (h _)
      cases y with
      | inl => trivial
      | inr => exact Or.inl rfl
  | dia a ih =>
    obtain ⟨pos,sub⟩ := ha
    have ind := ih (d-1) (by omega) sub
    cases x with
    | inl i =>
      constructor
      · rintro ⟨y,edge,h⟩
        refine ⟨paint c y,?_,(ind y ?_).mp h⟩
        · cases y with
          | inl j => exact edge
          | inr p => rw [seen_paint c i p edge]; exact (hc _).1
        · cases y with
          | inl => trivial
          | inr p =>
            by_cases h1 : d = 1
            · exact Or.inl (by omega)
            exact Or.inr ⟨by omega,seen_paint c i p edge⟩
      · rintro ⟨j,edge,h⟩
        exact ⟨.inl j,edge,(ind (.inl j) trivial).mpr h⟩
    | inr p =>
      obtain ⟨one,eq⟩ := Or.resolve_left ok (by omega)
      constructor
      · rintro ⟨y,_,h⟩
        refine ⟨paint c y,by rw [eq]; exact (hc _).2,(ind y ?_).mp h⟩
        cases y with
        | inl => trivial
        | inr => exact Or.inl (by omega)
      · rintro ⟨j,_,h⟩
        refine ⟨.inr (hiddenCell j),True.intro,(ind (.inr (hiddenCell j)) (Or.inl (by omega))).mpr ?_⟩
        rw [hidden_paint]
        exact h

def depthTwoBound (a : Formula) :=
  2^(parts a).length + 4^(2^(parts a).length)

def almostSureLogic (u : Bool) (a : Formula) := inFragment u a ∧ fairFormula a

theorem index_profile_failure {a : Formula} {T : Fin m → Fin m → Prop}
    (fail : ¬ valid (profileFrame T) a) :
    ∃ k, k ≤ m+4^m ∧ ∃ S : Fin k → Fin k → Prop,
      validatesTheory S fairFormula ∧ ¬ valid S a ∧
      fairLimit (fun _ R => ∃ f, mapsOnto R S f) := by
  obtain ⟨l,len,cover⟩ := profile_list m
  obtain ⟨k,lk,S,eq,g,hg⟩ := index_relation (profileFrame T) l cover
  refine ⟨k,?_,S,fun b hb => (eq b).mp (profile_valid T hb),fun hv => fail ((eq a).mpr hv),?_⟩
  · rwa [len] at lk
  · apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R (profileFrame T) f)
      (Q := fun _ R => ∃ f, mapsOnto R S f) (fair_profile_image T)
    rintro n R ⟨f,hf⟩
    refine ⟨g ∘ f,?_,?_⟩
    · intro i
      obtain ⟨y,rfl⟩ := hg.1 i
      obtain ⟨z,rfl⟩ := hf.1 y
      exact ⟨z,rfl⟩
    intro y i
    rw [Function.comp_apply,hg.2]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (hf.2 _ _).mp hz
      exact ⟨w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨f w,(hf.2 _ _).mpr ⟨w,hw,rfl⟩,rfl⟩

/-- A nonvalidity of the base admits a bounded finite counterframe
validating *every* almost sure formula, including universal ones. -/
theorem shallow_counterframe {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {a : Formula} (ha : shallow 2 a) (bad : ¬ valid B a) :
    ∃ k, k ≤ depthTwoBound a ∧ ∃ S : Fin k → Fin k → Prop,
      validatesTheory S fairFormula ∧ ¬ valid S a ∧
      fairLimit (fun _ R => ∃ f, mapsOnto R S f) := by
  obtain ⟨m,le,T,⟨c,hc⟩,h⟩ := finite_centre_of_base_failure ext bad
  obtain ⟨V,hV⟩ := Classical.not_forall.mp h
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hV
  have fail : ¬ valid (profileFrame T) a := fun hv =>
    hx ((profile_truth hc V a 2 (by decide) ha (.inl x) trivial).mp (hv _ _))
  obtain ⟨k,lk,hk⟩ := index_profile_failure fail
  exact ⟨k,Nat.le_trans lk (Nat.add_le_add le (Nat.pow_le_pow_right (by decide) le)),hk⟩

theorem shallow_base_iff {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {a : Formula} (ha : shallow 2 a) : fairFormula a ↔ valid B a := by
  refine ⟨?_,fair_base_validity ext⟩
  intro fair
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,sat,fail,_⟩ := shallow_counterframe ext ha bad
  exact fail (sat a fair)

theorem shallow_zero_one {a : Formula} (ha : shallow 2 a) :
    fairFormula a ∨ fairLimit (fun _ R => ¬ valid R a) := by
  by_cases h : valid bitFrame a
  · exact Or.inl (fair_base_validity bit_frame_extensions h)
  obtain ⟨_,_,S,_,fail,freq⟩ := shallow_counterframe bit_frame_extensions ha h
  right
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R S f)
    (Q := fun _ R => ¬ valid R a) freq
  rintro _ _ ⟨f,hf⟩ hv
  exact fail (image_valid hf hv)

theorem depth_two_fmp {a : Formula} (frag : inFragment false a)
    (le : localDepth a ≤ 2) (bad : ¬ almostSureLogic false a) :
    ∃ k, k ≤ depthTwoBound a ∧ ∃ S : Fin k → Fin k → Prop,
      validatesTheory S fairFormula ∧ ¬ valid S a ∧
      fairLimit (fun _ R => ∃ f, mapsOnto R S f) :=
  shallow_counterframe bit_frame_extensions (shallow_basic frag 2 le)
    (fun h => bad ⟨frag,fair_base_validity bit_frame_extensions h⟩)

end RandomKripke
