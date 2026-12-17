import RandomKripke.StarDeletion

/-! One formula per orientation pattern. Its local diamond occurrence
count equals the number of requirements, even for mixed directions. -/

namespace RandomKripke
open Formula

theorem valid_via_centre {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (a : Formula) (h : ∀ R : Nat → Nat → Prop, hasCentre R → valid R a) : valid B a := by
  intro V x
  obtain ⟨l,_,mark⟩ := centre_markers B V a
  obtain ⟨n,hn⟩ := list_bounded_nat l
  obtain ⟨c,_,_,hc⟩ := ext n (fun _ => True) (fun _ => True) True
  have links (y : Nat) (hy : y ∈ l) : B y c ∧ B c y :=
    ⟨(hc y (hn y hy)).1.mpr True.intro,(hc y (hn y hy)).2.mpr True.intro⟩
  have cent : hasCentre (completeAt B c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩⟩
  exact (mark c links x).mp (h _ cent V x)

def impliesHere (a b : Formula) := neg (conj a (neg b))

theorem implies_here_iff {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)
    (x : X) (a b : Formula) :
    holds R V (impliesHere a b) x ↔ (holds R V a x → holds R V b x) := by
  simp [impliesHere,holds]

theorem somewhere_iff {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)
    (x : X) (a : Formula) : holds R V (somewhere a) x ↔ ∃ y, holds R V a y := by
  simp [somewhere,holds,Classical.not_forall]

section Signed
variable {d : Nat} (row : Fin d → Bool)

def signedPremise (i : Fin d) :=
  if row i then somewhere (neg (dia (atom i.val))) else somewhere (atom i.val)

def signedGoal (i : Fin d) :=
  if row i then neg (atom i.val) else dia (atom i.val)

def signedFormula := impliesHere (allIndices (signedPremise row))
  (somewhere (allIndices (signedGoal row)))

theorem signed_cost : cost (signedFormula row) = d := by
  have hl (l : List (Fin d)) :
      cost (andOver (signedPremise row) l) + cost (andOver (signedGoal row) l) = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [andOver,cost,andOver,cost,List.length_cons]
      have h : cost (signedPremise row i) + cost (signedGoal row i) = 1 := by
        cases e : row i <;> simp [signedPremise,signedGoal,e,cost,somewhere]
      omega
  exact (hl (List.finRange d)).trans List.length_finRange

theorem signed_base_valid {B : Nat → Nat → Prop} (ext : realizesExtensions B) :
    valid B (signedFormula row) := by
  apply valid_via_centre ext
  rintro R ⟨c,hc⟩ V x
  rw [signedFormula,implies_here_iff,all_indices_iff,somewhere_iff]
  intro h
  refine ⟨c,(all_indices_iff R V c _).mpr ?_⟩
  intro i
  have hi := h i
  cases e : row i with
  | false =>
    simp only [signedPremise,e,Bool.false_eq_true,↓reduceIte,somewhere_iff] at hi
    obtain ⟨y,hy⟩ := hi
    simp only [signedGoal,e,Bool.false_eq_true,↓reduceIte]
    exact ⟨y,(hc y).2,hy⟩
  | true =>
    simp only [signedPremise,e,↓reduceIte,somewhere_iff] at hi
    obtain ⟨y,hy⟩ := hi
    simp only [signedGoal,e,↓reduceIte]
    exact fun h => hy ⟨c,(hc y).1,h⟩

/-- Any vertex can serve as the point of refutation. -/
theorem signed_refutation {X : Type} (R : X → X → Prop) (x : X) (v : Fin d → X)
    (miss : ¬ ∃ z, ∀ i, requiredEdge R (row i) (v i) z) :
    ¬ valid R (signedFormula row) := by
  let W := fun (i : Fin d) (z : X) => if row i then ¬ R (v i) z else z = v i
  let V := fun (j : Nat) (z : X) => if h : j < d then W ⟨j,h⟩ z else False
  have ve (i : Fin d) (z : X) : V i.val z ↔ W i z := by simp [V,i.isLt]
  intro hv
  have h := hv V x
  rw [signedFormula,implies_here_iff,all_indices_iff,somewhere_iff] at h
  have hp (i : Fin d) : holds R V (signedPremise row i) x := by
    cases e : row i with
    | false =>
      simp only [signedPremise,e,Bool.false_eq_true,↓reduceIte,somewhere_iff,holds,ve,W]
      exact ⟨v i,rfl⟩
    | true =>
      simp only [signedPremise,e,↓reduceIte,somewhere_iff,holds,ve,W]
      exact ⟨v i,fun ⟨_,he,hn⟩ => hn he⟩
  obtain ⟨z,hz⟩ := h hp
  apply miss
  refine ⟨z,?_⟩
  intro i
  have hi := (all_indices_iff R V z _).mp hz i
  cases e : row i <;>
    simpa [signedGoal,requiredEdge,e,holds,ve,W] using hi

end Signed
end RandomKripke
