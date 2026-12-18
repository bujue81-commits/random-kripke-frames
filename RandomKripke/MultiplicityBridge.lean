import RandomKripke.ShallowInterpolation

/-! A depth one versus depth three obstruction. The two probability
estimates are explicit hypotheses, separate from the unconditional
depth-two obstruction in CraigDepth. -/

namespace RandomKripke
open Formula

variable {X : Type}

def twoCopies := conj (dia (conj (atom 0) (atom 1)))
                       (dia (conj (atom 0) (neg (atom 1))))

def markedRule :=
  let active := levelOr (atom 0) (atom 2)
  conj (craigArrow active (neg (dia active)))
       (craigArrow (dia (atom 0)) (dia (conj (atom 2) (neg (atom 0)))))

def markConclusion := neg (everywhere false markedRule)

theorem mark_syntax : inFragment false twoCopies ∧ inFragment false markConclusion ∧
    localDepth twoCopies = 1 ∧ localDepth markConclusion = 3 ∧
    ∀ i, sharedLetter twoCopies markConclusion i ↔ i = 0 := by
  simp [twoCopies,markConclusion,everywhere,boxHere,markedRule,craigArrow,levelOr,
    inFragment,localDepth,sharedLetter,parts]
  intro i
  omega

def singletonTrace (R : X → X → Prop) (S : X → Prop) (x : X) :=
  ∃ z, R z x ∧ ∀ y, S y → R z y → y = x

def twoTraceProperty (R : X → X → Prop) :=
  ∀ S : X → Prop, (∀ x y, S x → S y → ¬ R x y) →
  ∀ x y, S x → S y → x ≠ y → singletonTrace R S x ∨ singletonTrace R S y

theorem mark_valid (trace : fairLimit (fun _ R => twoTraceProperty R)) :
    fairFormula (craigArrow twoCopies markConclusion) := by
  apply fairTypical.mono (P := fun _ R => twoSteps R ∧ twoTraceProperty R)
    (Q := fun _ R => valid R (craigArrow twoCopies markConclusion))
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => twoTraceProperty R)
      fair_two_steps trace)
  rintro n R ⟨step,prop⟩ V x
  apply craig_arrow_iff.mpr
  rintro ⟨⟨i,_,pi,qi⟩,⟨j,_,pj,qj⟩⟩ all
  have h := (everywhere_iff R V x false (fun _ => step) markedRule).mp all
  let S := fun z => V 0 z ∨ V 2 z
  have ind : ∀ u v, S u → S v → ¬ R u v := by
    intro u v a b e
    have hit := (level_or_iff R V u (atom 0) (atom 2)).mpr a
    exact craig_arrow_iff.mp (h u).1 hit ⟨v,e,(level_or_iff R V v _ _).mpr b⟩
  have avoid (z) (p : V 0 z) : ¬ singletonTrace R S z := by
    rintro ⟨u,e,only⟩
    obtain ⟨t,r,k,no⟩ := craig_arrow_iff.mp (h u).2 ⟨z,e,p⟩
    exact no ((only t (Or.inr k) r).symm ▸ p)
  have ne : i ≠ j := fun e => qj (e ▸ qi)
  exact (prop S ind i j (Or.inl pi) (Or.inl pj) ne).elim (avoid i pi) (avoid j pj)

def markFive (i j : Fin 5) :=
  j = 1 ∨ j = 3 ∨ j = 4 ∨ (3 ≤ i.val ∧ j = 0) ∨ (i = 4 ∧ j = 2)

def markFiveColour (p : Nat) (i : Fin 5) := if p = 0 then i = 2 else i = 0

theorem mark_five_failure : ¬ holds markFive markFiveColour markConclusion 4 := by
  have step : twoSteps markFive := by
    intro x y
    exact ⟨4,Or.inr (Or.inr (Or.inl rfl)),by revert y; unfold markFive; decide⟩
  intro no
  apply no
  apply (everywhere_iff _ _ _ _ (fun _ => step) _).mpr
  simp only [markedRule,holds,craigArrow,levelOr,markFiveColour,markFive]
  decide

/-- In the common quotient, 2 carries the shared letter, 1 sees it,
and every point sees 0 and 1. -/
def markThree (i j : Fin 3) := j ≠ 2 ∨ i = 1

def fiveMap (i : Fin 5) : Fin 3 := if i = 2 then 2 else if i = 4 then 1 else 0

theorem mark_five_map : mapsOnto markFive markThree fiveMap := by
  unfold mapsOnto markThree markFive fiveMap
  decide

noncomputable def eighteenMap : ProfilePoint 2 → Fin 3 := by
  classical
  exact fun z => match z with
    | .inl _ => 2
    | .inr t => if ∃ i, t.2 i then 1 else 0

def testCell (p : Prop) : ProfilePoint 2 := .inr (fun _ => True,fun _ => p)

theorem mark_eighteen_map : mapsOnto craigFrame markThree eighteenMap := by
  classical
  have zero : eighteenMap (testCell False) = 0 := by simp [testCell,eighteenMap]
  have one : eighteenMap (testCell True) = 1 := by simp [testCell,eighteenMap]
  have always (z : ProfilePoint 2) (p) : craigFrame z (testCell p) := by
    cases z <;> trivial
  have two (z : ProfilePoint 2) : eighteenMap z = 2 ↔ ∃ i, z = .inl i := by
    cases z with
    | inl i => exact ⟨fun _ => ⟨i,rfl⟩,fun _ => rfl⟩
    | inr t =>
      simp only [eighteenMap]
      split <;> simp
  have hit (z : ProfilePoint 2) : eighteenMap z = 1 ↔ ∃ i, craigFrame z (.inl i) := by
    cases z with
    | inl i => simp [eighteenMap,craigFrame,profileFrame,craigOld]
    | inr t =>
      simp only [eighteenMap,craigFrame,profileFrame]
      split <;> simp_all
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact ⟨_,zero⟩
    · exact ⟨_,one⟩
    exact ⟨.inl 0,rfl⟩
  intro z i
  constructor
  · intro h
    rcases cases3 i with rfl|rfl|rfl
    · exact ⟨_,always _ _,zero⟩
    · exact ⟨_,always _ _,one⟩
    obtain ⟨j,e⟩ := (hit z).mp (h.resolve_left (fun no => no rfl))
    exact ⟨.inl j,e,rfl⟩
  · rintro ⟨y,e,rfl⟩
    by_cases h : eighteenMap y = 2
    · obtain ⟨j,rfl⟩ := (two y).mp h
      exact Or.inr ((hit z).mpr ⟨j,e⟩)
    exact Or.inl h

def copyColour (p : Nat) (z : ProfilePoint 2) : Prop :=
  if p = 0 then ∃ i, z = .inl i else z = .inl 0

theorem copies_witness : holds craigFrame copyColour twoCopies (testCell True) :=
  ⟨⟨.inl 0,trivial,⟨0,rfl⟩,rfl⟩,⟨.inl 1,trivial,⟨1,rfl⟩,by
    simp [holds,copyColour]⟩⟩

theorem copy_agreement {i : Formula} (only : lettersIn (fun j => j = 0) i) :
    holds craigFrame copyColour i (testCell True) ↔ holds markFive markFiveColour i 4 := by
  let U := fun (_ : Nat) (j : Fin 3) => j = 2
  have eq1 : holds craigFrame copyColour i (testCell True) ↔
      holds markThree U i (eighteenMap (testCell True)) := by
    refine Iff.trans (agree_on_letters ?_ only _) (pullback mark_eighteen_map U i _)
    rintro _ rfl z
    cases z with
    | inl j => simp [copyColour,U,eighteenMap]
    | inr t =>
      by_cases h : ∃ j, t.2 j <;> simp [copyColour,U,eighteenMap,h]
  have eq2 : holds markFive markFiveColour i 4 ↔ holds markThree U i (fiveMap 4) := by
    refine Iff.trans (agree_on_letters ?_ only _) (pullback mark_five_map U i _)
    rintro _ rfl z
    by_cases h : z = 2 <;> by_cases k : z = 4 <;> simp [fiveMap,markFiveColour,U,h,k]
  have e : eighteenMap (testCell True) = fiveMap 4 := by
    simp [eighteenMap,testCell,fiveMap]
  rw [eq1,eq2,e]

theorem copies_no_interpolant (pos : positiveImage markFive) :
    ¬ ∃ i, interpolates twoCopies markConclusion i := by
  rintro ⟨i,letters,left,right⟩
  have e : sharedLetter twoCopies markConclusion = (fun j => j = 0) :=
    funext fun j => propext (mark_syntax.2.2.2.2 j)
  rw [e] at letters
  have h := craig_arrow_iff.mp (profile_valid craigOld left copyColour _) copies_witness
  have ok := (positive_image_iff markFive (by decide)).mp pos _ right markFiveColour 4
  exact mark_five_failure (craig_arrow_iff.mp ok ((copy_agreement letters).mp h))

end RandomKripke
