import RandomKripke.ReserveSupport
import RandomKripke.ThreeLevels
import RandomKripke.SignedTests

/-! The core and mark are exclusive, while the remaining tests can overlap.
The mark cap and the semantics of the guard are unconditional. -/
namespace RandomKripke
open Formula

variable {d : Nat} {X : Type} {R : X → X → Prop} {P : Fin d → X → Prop}
  {a b : Fin d}

def reserveData (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  (∀ i, ∃ x, P i x) ∧ ∀ x,
    (P a x → ∀ i, P i x ↔ i = a) ∧
    (P b x → ∀ i, P i x ↔ i = b) ∧
    (((∀ i, ¬ P i x) ∧ reaches R (P a) x) ∨
      (¬ (∀ i, ¬ P i x) ∧ seesMask R P (fun i => i ≠ a ∧ i ≠ b) x))

def reserveTests (a b : Fin d) : Restriction d := fun _ R P => reserveData a b R P

theorem reserve_unique_mark (ab : a ≠ b) (cap : markCapacity R) (h : reserveData a b R P) :
    ∀ x y, P b x → P b y → x = y := by
  apply cap (P a) (P b) (fun x hb ha => ab (((h.2 x).2.1 hb a).mp ha))
  · intro x y hx hy e
    rcases (h.2 x).2.2 with ⟨empty,_⟩ | ⟨_,hit⟩
    · exact hx.elim (empty a) (empty b)
    rcases hy with ha | hb
    · exact ((hit a).mp ⟨y,e,ha⟩).1 rfl
    exact ((hit b).mp ⟨y,e,hb⟩).2 rfl
  intro x hb
  rcases (h.2 x).2.2 with ⟨_,ha⟩ | ⟨_,hit⟩
  · exact ha
  exact False.elim (((hit b).mp hb).2 rfl)

/-- An attainable reserve hit mask is a union of present memberships. -/
def reserveJoin (a b : Fin d) (P : Fin d → X → Prop) (I : Fin d → Prop) :=
  ¬ I a ∧ ¬ I b ∧ ∀ i, I i → ∃ x, P i x ∧ ∀ j, P j x → I j

theorem reserve_join_of_hits (a b : Fin d) (z : X) (R : X → X → Prop)
    (P : Fin d → X → Prop) (h : reserveData a b R P) :
    reserveJoin a b P (fun i => i ≠ a ∧ i ≠ b ∧ reaches R (P i) z) := by
  refine ⟨fun e => e.1 rfl, fun e => e.2.1 rfl, ?_⟩
  rintro i ⟨ia,ib,x,e,hx⟩
  refine ⟨x,hx,?_⟩
  intro j hj
  refine ⟨?_,?_,x,e,hj⟩
  · rintro rfl
    exact ia (((h.2 x).1 hj i).mp hx)
  rintro rfl
  exact ib (((h.2 x).2.1 hj i).mp hx)

def reservePattern (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop)
    (I : Fin d → Prop) (p : Prop) :=
  ∃ z, (∀ i, ¬ P i z) ∧ reaches R (P a) z ∧ (reaches R (P b) z ↔ p) ∧
    ∀ i, i ≠ a → i ≠ b → (reaches R (P i) z ↔ I i)

/-- Every possible union containing this membership occurs with both bits. -/
def reserveSafe (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) (x : X) :=
  (∃ i, P i x) ∧ ¬ P a x ∧ ¬ P b x ∧
    ∀ I, reserveJoin a b P I → (∀ i, P i x → I i) → ∀ p, reservePattern a b R P I p

def reservePass (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  (∃ x, reserveSafe a b R P x) ∧
  ((∃ p, reservePattern a b R P (fun _ => False) p) →
    ∀ i, i ≠ a → i ≠ b → ∃ x, P i x ∧ reserveSafe a b R P x)

noncomputable def reserveCondition (a b : Fin d) (T : Fin d → Formula) :=
  let blank := maskFormula T (fun _ => False)
  let live := maskFormula (fun i => dia (T i)) (fun i => i ≠ a ∧ i ≠ b)
  conj (allIndices (fun i => somewhere (T i))) (globalBox
    (conj (impliesHere (T a) (maskFormula T (fun i => i = a)))
      (conj (impliesHere (T b) (maskFormula T (fun i => i = b)))
        (levelOr (conj blank (dia (T a))) (conj (neg blank) live)))))

noncomputable def reserveGuard (a b : Fin d) (T : Fin d → Formula) (f : Formula) :=
  impliesHere (reserveCondition a b T) f

theorem reserve_condition_iff (a b : Fin d) (R : X → X → Prop)
    (V : Nat → X → Prop) (x : X) (T : Fin d → Formula) :
    holds R V (reserveCondition a b T) x ↔ reserveData a b R (fun i => holds R V (T i)) := by
  simp only [reserveCondition,holds,all_indices_iff,somewhere_iff,implies_here_iff,
    level_or_iff,mask_formula_iff,iff_false,reserveData,reaches,seesMask]

theorem reserve_guard_tests (a b : Fin d) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    testsIn T (reserveGuard a b T f) := by
  have basic := mask_formula_tests (T := T) (U := T) (fun _ => False) closed
  have live := mask_formula_tests (T := T) (U := fun i => dia (T i))
    (fun i => i ≠ a ∧ i ≠ b) (fun i => ⟨⟨i,rfl⟩,closed i⟩)
  have all := tests_all_indices (T := T) (f := fun i => somewhere (T i)) closed
  exact ⟨⟨all,⟨closed a,mask_formula_tests _ closed⟩,⟨closed b,mask_formula_tests _ closed⟩,
    ⟨basic,⟨a,rfl⟩,closed a⟩,basic,live⟩,test⟩

end RandomKripke
