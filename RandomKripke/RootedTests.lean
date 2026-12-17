import RandomKripke.SignedTests

/-! The root need not see every selected column. It suffices that every
column is reached in one or two steps through selected columns. The tests
at depth two are reused without a second charge for the same syntax. -/

namespace RandomKripke
open Formula

section Trees
variable {k : Nat}

structure Routing (k : Nat) where
  first : Fin k → Bool
  child : Fin k → Fin k → Bool
  leaf : ∀ i j, child i j = true → first j = false
  parent : ∀ j, first j = false → ∃ i, first i = true ∧ child i j = true

def groupTests (p : Fin k → Bool) (f : Fin k → Formula) :=
  andOver (fun i => dia (f i)) ((List.finRange k).filter p)

theorem group_iff {X : Type} (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (p : Fin k → Bool) (f : Fin k → Formula) :
    holds R V (groupTests p f) x ↔
      ∀ i, p i = true → ∃ y, R x y ∧ holds R V (f i) y := by
  simp [groupTests,and_over_iff,List.mem_finRange,holds]

theorem group_syntax {p : Fin k → Bool} {f : Fin k → Formula}
    {d : Nat} {T : Fin d → Formula}
    (ok : ∀ i, p i = true → testsIn T (dia (f i)) ∧ localOnly (f i)) :
    testsIn T (groupTests p f) ∧ localOnly (groupTests p f) := by
  have hl (l : List (Fin k)) (h : ∀ i ∈ l, p i = true) :
      testsIn T (andOver (fun i => dia (f i)) l) ∧
      localOnly (andOver (fun i => dia (f i)) l) := by
    induction l with
    | nil => simp [andOver,testsIn,localOnly]
    | cons i l ih =>
      rw [List.forall_mem_cons] at h
      have a := ok i h.1
      have b := ih h.2
      exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩
  exact hl _ (fun _ hi => (List.mem_filter.mp hi).2)

variable (D : Routing k)

def routedAtom (i : Fin k) :=
  if D.first i then conj (atom i.val) (groupTests (D.child i) (fun j => atom j.val))
  else atom i.val

def routedGoal := groupTests (fun _ => true) (routedAtom D)
def routedFormula := impliesHere (groupTests D.first (routedAtom D)) (dia (routedGoal D))

def routedTable : Fin (k+1) → Formula :=
  Fin.cases (motive := fun _ => Formula) (routedGoal D) (routedAtom D)

theorem routed_syntax :
    testsIn (routedTable D) (routedFormula D) ∧ localOnly (routedFormula D) := by
  have h (i : Fin k) :
      testsIn (routedTable D) (dia (routedAtom D i)) ∧ localOnly (routedAtom D i) := by
    have hi : ∃ j, routedTable D j = routedAtom D i :=
      ⟨i.succ,by simp [routedTable]⟩
    have hc : testsIn (routedTable D) (groupTests (D.child i) (fun j => atom j.val)) ∧
        localOnly (groupTests (D.child i) (fun j => atom j.val)) := by
      apply group_syntax
      intro j hj
      have e : routedTable D j.succ = atom j.val := by
        simp [routedTable,routedAtom,D.leaf i j hj]
      exact ⟨⟨⟨_,e⟩,True.intro⟩,True.intro⟩
    refine ⟨⟨hi,?_⟩,?_⟩ <;> cases e : D.first i <;>
      simp [routedAtom,e,testsIn,localOnly,hc.1,hc.2]
  have left := group_syntax (p := D.first) (fun i _ => h i)
  have right := group_syntax (p := fun _ => true) (fun i _ => h i)
  have top : routedTable D 0 = routedGoal D := by simp [routedTable]
  exact ⟨⟨left.1,⟨⟨_,top⟩,right.1⟩⟩,⟨left.2,right.2⟩⟩

theorem routed_base_valid {B : Nat → Nat → Prop} (ext : realizesExtensions B) :
    valid B (routedFormula D) := by
  apply valid_via_centre ext
  rintro R ⟨c,hc⟩ V x
  rw [routedFormula,implies_here_iff,group_iff]
  intro hp
  refine ⟨c,(hc x).1,(group_iff R V c _ _).mpr ?_⟩
  intro j _
  cases e : D.first j with
  | true =>
    obtain ⟨y,_,hy⟩ := hp j e
    exact ⟨y,(hc y).2,hy⟩
  | false =>
    obtain ⟨i,hi,hij⟩ := D.parent j e
    obtain ⟨y,_,hy⟩ := hp i hi
    simp only [routedAtom,hi,↓reduceIte,holds,group_iff] at hy
    obtain ⟨z,_,hz⟩ := hy.2 j hij
    refine ⟨z,(hc z).2,?_⟩
    simpa [routedAtom,e,holds] using hz

theorem routed_refutation {X : Type} (R : X → X → Prop) (x : X) (v : Fin k → X)
    (first : ∀ i, D.first i = true → R x (v i))
    (step : ∀ i j, D.child i j = true → R (v i) (v j))
    (miss : ¬ ∃ z, R x z ∧ ∀ i, R z (v i)) : ¬ valid R (routedFormula D) := by
  let V := fun (a : Nat) (y : X) => ∃ i, i.val = a ∧ y = v i
  have ve (i : Fin k) (z : X) : V i.val z ↔ z = v i := by
    constructor
    · rintro ⟨j,hj,hz⟩
      rwa [← Fin.ext hj]
    · exact fun hz => ⟨i,rfl,hz⟩
  intro hv
  have h := hv V x
  rw [routedFormula,implies_here_iff,group_iff] at h
  have hp (i : Fin k) (hi : D.first i = true) :
      ∃ y, R x y ∧ holds R V (routedAtom D i) y := by
    refine ⟨v i, first i hi,?_⟩
    simp only [routedAtom,hi,↓reduceIte,holds,group_iff,ve]
    exact ⟨True.intro,fun j hj => ⟨v j,step i j hj,rfl⟩⟩
  obtain ⟨z,he,hz⟩ := h hp
  refine miss ⟨z,he,?_⟩
  intro i
  obtain ⟨y,hy,hval⟩ := (group_iff R V z _ _).mp hz i rfl
  have eq : y = v i := by
    cases e : D.first i <;> simp [routedAtom,e,holds,ve] at hval
    · exact hval
    · exact hval.1
  exact eq ▸ hy

end Trees
end RandomKripke
