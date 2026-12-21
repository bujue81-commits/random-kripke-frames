import RandomKripke.CrossLimit
import RandomKripke.ExcludedThree

/-! A formula in both almost sure logics and the enlarged simultaneous
list of excluded three-letter representatives. -/
namespace RandomKripke
open Formula ProfileRules

def crossExclusion :=
  let a := atom 0
  let b := atom 1
  neg (conj (somewhere a) (conj (somewhere b) (globalBox
    (conj (craigArrow a (neg (dia b)))
      (conj (craigArrow b (neg (dia a)))
        (craigArrow (conj (neg a) (neg b)) (conj (dia a) (dia b))))))))

theorem cross_exclusion_iff {X : Type} {R : X → X → Prop} {V : Nat → X → Prop} (x : X) :
    ¬ holds R V crossExclusion x ↔ crossPair R (V 0) (V 1) := by
  simp only [crossExclusion,holds,Classical.not_not,somewhere,Classical.not_forall,
    craig_arrow_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun i => (h i).1,fun i => (h i).2.1,
      fun i p q => (h i).2.2 ⟨p,q⟩⟩
  rintro ⟨a,b,d,e,f⟩
  exact ⟨a,b,fun i => ⟨d i,e i,fun h => f i h.1 h.2⟩⟩

theorem fair_cross_formula : fairFormula crossExclusion ∧ fairFormula (localize crossExclusion) := by
  have h : fairFormula crossExclusion := by
    apply fairTypical.mono (P := fun _ R => ¬ ∃ P Q, crossPair R P Q)
      (Q := fun _ R => valid R crossExclusion) fair_no_cross_pair
    intro n R no V x
    exact Classical.byContradiction (fun bad => no ⟨_,_,(cross_exclusion_iff x).mp bad⟩)
  exact ⟨h,(fair_localize _).mpr h⟩

def crossFour : List Nat :=
  [0x1f1b1d89125b300e,0x1f1b1d89135b3106,0x1f1b1f8b125b300c,0x1f1b1f8b135b3104]

def excludedWithCross := excludedThree ++ crossFour

theorem cross_four_check : ∀ r ∈ crossFour, (r,0x1010108010503000) ∈ eightReductions := by
  simp only [crossFour,eightReductions,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  grind

set_option maxHeartbeats 8000000 in
theorem excluded_with_cross_size :
    excludedWithCross.length = 183 ∧ excludedWithCross.Nodup := by decide +kernel

def noListedRule (l : List Nat) : LabelledEvent :=
  fun _ R => ∀ r ∈ l, ∀ g : Rule 3,
    (∀ M H, g M H → ruleBits r M H) → ¬ ∃ P, satisfies g R P

theorem fair_cross_four : fairLimit (noListedRule crossFour) := by
  let E : LabelledEvent := fun _ R => ∀ r, (r,0x1010108010503000) ∈ eightReductions →
      ((∃ P, satisfies (ruleBits r) R P) ↔ ∃ A B, crossPair R A B)
  apply fairTypical.mono (P := fun n R => E n R ∧ ¬ ∃ A B, crossPair R A B)
    (Q := noListedRule crossFour) (fairTypical.meet (P := E)
      (Q := fun _ R => ¬ ∃ A B, crossPair R A B) fair_cross_reduction fair_no_cross_pair)
  rintro n R ⟨eq,no⟩ r hr g sub ⟨P,sat⟩
  exact no ((eq r (cross_four_check r hr)).mp ⟨P,fun x => sub _ _ (sat x)⟩)

theorem fair_excluded_with_cross : fairLimit (noListedRule excludedWithCross) := by
  apply fairTypical.mono (P := fun n R => noListedRule excludedThree n R ∧ noListedRule crossFour n R)
    (Q := noListedRule excludedWithCross)
    (fairTypical.meet (P := noListedRule excludedThree) (Q := noListedRule crossFour)
      fair_excluded_three fair_cross_four)
  intro n R h r hr
  exact (List.mem_append.mp hr).elim (h.1 r) (h.2 r)

theorem excluded_with_cross_no_image {r : Nat} (mem : r ∈ excludedWithCross)
    {g : Rule 3} (sub : ∀ M H, g M H → ruleBits r M H) : ¬ ruleImage g := by
  rintro ⟨m,S,pos,P,sat⟩
  apply pos
  apply fairTypical.mono (P := noListedRule excludedWithCross)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R S f) fair_excluded_with_cross
  rintro _ _ no ⟨f,onto⟩
  exact no r mem g sub ⟨_,shadow_rule_pullback onto sat⟩

end RandomKripke
