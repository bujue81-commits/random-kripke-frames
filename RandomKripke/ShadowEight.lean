import RandomKripke.ShadowLimit
import RandomKripke.RuleUnions

/-! An eight-point image for the 23-row rule 081d1b8f00513198.
The same valuation uses only five rows, so any rule containing them works. -/
namespace RandomKripke
open ProfileRules

def triangleOmissions : Omissions 3 := [(0,1),(0,2),(1,0),(1,2),(2,2)]

theorem triangle_sparse : shadowSparse triangleOmissions := by
  refine ⟨by decide,?_⟩
  intro f h
  have a : f 0 = 0 ∨ f 0 = 1 := by have := h 0; omega
  have b : f 1 = 0 ∨ f 1 = 1 := by have := h 1; omega
  have c : f 2 = 0 ∨ f 2 = 1 := by have := h 2; omega
  rw [show List.finRange 3 = [0,1,2] by decide]
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
    simp [triangleOmissions,tally,a,b,c]

def triangleMap : ShadowPoint 3 → Fin 8
  | .inl i => ⟨i.val,by omega⟩
  | .inr (some (false,i)) => ⟨4+i.val,by omega⟩
  | .inr (some (true,i)) => if i = 2 then 7 else 3
  | .inr none => 3

def triangleRow (x : Fin 8) : Nat :=
  [249,250,123,255,254,253,251,255][x.val]'(by simp)

def triangleEight (x y : Fin 8) := (triangleRow x).testBit y.val = true

set_option maxHeartbeats 2000000 in
theorem triangle_quotient :
    mapsOnto (shadowFrame triangleOmissions) triangleEight triangleMap := by
  simp only [mapsOnto,Sum.forall,Sum.exists,Option.forall,Option.exists,
    Prod.forall,Prod.exists,Bool.forall_bool,Bool.exists_bool,shadowFrame,triangleEight,
    triangleOmissions,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false]
  repeat' apply And.intro
  all_goals decide

theorem shadow_quotient_limit {m : Nat} (E : Omissions m) (sp : shadowSparse E) (hm : 0 < m)
    {Y : Type} {D : Y → Y → Prop} {g : ShadowPoint m → Y}
    (quot : mapsOnto (shadowFrame E) D g) :
    fairLimit (fun _ R => ∃ f, mapsOnto R D f) := by
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R (shadowFrame E) f)
    (Q := fun _ R => ∃ f, mapsOnto R D f) (fair_shadow E sp hm)
  rintro n R ⟨f,h⟩
  refine ⟨g ∘ f,?_,?_⟩
  · intro i
    obtain ⟨y,rfl⟩ := quot.1 i
    obtain ⟨x,rfl⟩ := h.1 y
    exact ⟨x,rfl⟩
  intro x i
  rw [Function.comp_apply,quot.2]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨z,r,rfl⟩ := (h.2 _ _).mp e
    exact ⟨z,r,rfl⟩
  rintro ⟨z,r,rfl⟩
  exact ⟨_,(h.2 _ _).mpr ⟨z,r,rfl⟩,rfl⟩

theorem fair_triangle_eight :
    fairLimit (fun _ R => ∃ f, mapsOnto R triangleEight f) :=
  shadow_quotient_limit _ triangle_sparse (by decide) triangle_quotient

theorem triangle_eight_positive : positiveImage triangleEight := by
  intro no
  obtain ⟨_,_,yes,fail⟩ := fairTypical.possible (P := fun _ R =>
      (∃ f, mapsOnto R triangleEight f) ∧ ¬ ∃ f, mapsOnto R triangleEight f)
    (fairTypical.meet (P := fun _ R => ∃ f, mapsOnto R triangleEight f)
      (Q := fun _ R => ¬ ∃ f, mapsOnto R triangleEight f) fair_triangle_eight no)
  exact fail yes

def ruleBits (code : Nat) : Rule 3 := fun M H =>
  ∃ u v : Fin 8, (∀ i, M i ↔ u.val.testBit i.val = true) ∧
    (∀ i, H i ↔ v.val.testBit i.val = true) ∧ code.testBit (8*u.val+v.val) = true

def triangleMembership (x : Fin 8) : Nat := [1,2,7,0,0,0,0,4][x.val]'(by simp)
def triangleHits (x : Fin 8) : Nat := [5,6,3,7,7,7,7,7][x.val]'(by simp)
def triangleVal (i : Fin 3) (x : Fin 8) := (triangleMembership x).testBit i.val = true

def triangleSupport (code : Nat) :=
  ∀ x : Fin 8, code.testBit (8*triangleMembership x + triangleHits x) = true

theorem triangle_realizes {code : Nat} (h : triangleSupport code) :
    satisfies (ruleBits code) triangleEight triangleVal := by
  have hit : ∀ (x : Fin 8) (i : Fin 3),
      reaches triangleEight (triangleVal i) x ↔ (triangleHits x).testBit i.val = true := by
    unfold reaches triangleEight triangleVal
    decide
  have sz : ∀ x : Fin 8, triangleMembership x < 8 ∧ triangleHits x < 8 := by decide
  intro x
  exact ⟨⟨_,(sz x).1⟩,⟨_,(sz x).2⟩,fun _ => Iff.rfl,hit x,h x⟩

theorem shadow_rule_pullback {d : Nat} {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {f : X → Y} (onto : mapsOnto R D f) {g : Rule d} {P : Fin d → Y → Prop}
    (sat : satisfies g D P) : satisfies g R (fun i x => P i (f x)) := by
  intro x
  have eq : (fun i => reaches R (fun y => P i (f y)) x) = fun i => reaches D (P i) (f x) := by
    apply funext
    intro i
    apply propext
    constructor
    · rintro ⟨y,h,p⟩
      exact ⟨f y,(onto.2 _ _).mpr ⟨_,h,rfl⟩,p⟩
    rintro ⟨y,h,p⟩
    obtain ⟨z,e,rfl⟩ := (onto.2 _ _).mp h
    exact ⟨z,e,p⟩
  rw [eq]
  exact sat _

theorem triangle_support_image {code : Nat} (h : triangleSupport code) :
    ruleImage (ruleBits code) ∧ fairLimit (fun _ R => ∃ P, satisfies (ruleBits code) R P) := by
  refine ⟨⟨8,triangleEight,triangle_eight_positive,triangleVal,triangle_realizes h⟩,?_⟩
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R triangleEight f)
    (Q := fun _ R => ∃ P, satisfies (ruleBits code) R P) fair_triangle_eight
  rintro _ _ ⟨f,hf⟩
  exact ⟨_,shadow_rule_pullback hf (triangle_realizes h)⟩

theorem residual_23 :
    ruleImage (ruleBits 0x081d1b8f00513198) ∧
    fairLimit (fun _ R => ∃ P, satisfies (ruleBits 0x081d1b8f00513198) R P) :=
  triangle_support_image (by unfold triangleSupport; decide)

end RandomKripke
