import RandomKripke.ReserveCriterion
import RandomKripke.ReserveKernel

/-! Partial internal hits. The core and the mark remain exclusive.
Each present reserve membership has at least one full-hit representative.
The extension and target assertions below are probability inputs. -/
namespace RandomKripke
open Formula
variable {d : Nat} {a b : Fin d} {X : Type} {R : X → X → Prop} {P : Fin d → X → Prop}

def internalData (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  (∀ i, ∃ x, P i x) ∧
  (∀ x, (P a x → ∀ i, P i x ↔ i = a) ∧
    (P b x → ∀ i, P i x ↔ i = b) ∧
    (((∀ i, ¬ P i x) ∧ reaches R (P a) x) ∨
      (¬ (∀ i, ¬ P i x) ∧ ¬ reaches R (P a) x ∧ ¬ reaches R (P b) x))) ∧
  ∀ M : Fin d → Prop, (∃ x, ¬ (∀ i, ¬ P i x) ∧ ¬ P a x ∧ ¬ P b x ∧
    ∀ i, P i x ↔ M i) →
    ∃ y, (∀ i, P i y ↔ M i) ∧ seesMask R P (fun i => i ≠ a ∧ i ≠ b) y

theorem internal_unique_mark (ab : a ≠ b) (cap : markCapacity R) (h : internalData a b R P) :
    ∀ x y, P b x → P b y → x = y := by
  apply cap (P a) (P b) (fun x hb ha => ab (((h.2.1 x).2.1 hb a).mp ha))
  · intro x y hx hy e
    rcases (h.2.1 x).2.2 with ⟨empty,_⟩ | ⟨_,na,nb⟩
    · exact hx.elim (empty a) (empty b)
    exact hy.elim (fun ha => na ⟨_,e,ha⟩) (fun hb => nb ⟨_,e,hb⟩)
  intro x hb
  rcases (h.2.1 x).2.2 with ⟨_,ha⟩ | ⟨_,_,nb⟩
  · exact ha
  exact False.elim (nb hb)

/-- The full union is always required. With an empty exterior hit, also
require every attainable union containing all safe memberships. -/
def internalRequired (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop)
    (I : Fin d → Prop) :=
  (∀ i, I i ↔ i ≠ a ∧ i ≠ b) ∨
  ((∃ p, reservePattern a b R P (fun _ => False) p) ∧ reserveJoin a b P I ∧
    ∀ y, reserveSafe a b R P y → ∀ i, P i y → I i)

def internalPass (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  ∀ I, internalRequired a b R P I →
    (∃ x, P a x ∧ seesMask R P I x) ∧
    ∃ y, reserveSafe a b R P y ∧ seesMask R P I y ∧
      ∀ x, (∃ j, P j x) → ∀ i, P i y → reaches R (P i) x

/-- A tuple of at most d sources suffices even when many internal rows occur. -/
def internalExtension (a b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  ∀ I, internalRequired a b R P I →
    (∃ x, P a x ∧ seesMask R P I x) ∧
    ∀ v : Fin d → X, (∀ i, ∃ j, P j (v i)) →
      ∃ y, reserveSafe a b R P y ∧ seesMask R P I y ∧ ∀ i, R (v i) y

theorem internal_forced (h : internalData a b R P) (ext : internalExtension a b R P) :
    internalPass a b R P := by
  classical
  obtain ⟨z,hz⟩ := h.1 a
  have pick (i) : ∃ y, (∃ j, P j y) ∧
      (reaches R (P i) y → ∀ x, (∃ j, P j x) → reaches R (P i) x) := by
    by_cases m : ∃ x, (∃ j, P j x) ∧ ¬ reaches R (P i) x
    · obtain ⟨x,hx,no⟩ := m
      exact ⟨x,hx,fun yes => False.elim (no yes)⟩
    exact ⟨z,⟨a,hz⟩,fun _ x hx => Classical.byContradiction fun no => m ⟨x,hx,no⟩⟩
  intro I hi
  let v := fun i => Classical.choose (pick i)
  have spec (i) := Classical.choose_spec (pick i)
  obtain ⟨core,w⟩ := ext I hi
  obtain ⟨y,safe,hit,edges⟩ := w v (fun i => (spec i).1)
  exact ⟨core,y,safe,hit,fun x hx i hy => (spec i).2 ⟨_,edges i,hy⟩ x hx⟩

def internalNecessity (a b : Fin d) :=
  fairLimit (fun _ R => ∀ P, internalData a b R P → internalExtension a b R P)

def internalTargets (a b : Fin d) :=
  ∀ n (R : Fin n → Fin n → Prop) P, internalData a b R P → internalPass a b R P →
    (∀ x y, P b x → P b y → x = y) →
    ∀ l, ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin d → Fin k → Prop),
      positiveImage D ∧ reserveCopies b R P D Q l

def internalTests (a b : Fin d) : Restriction d := fun _ R P => internalData a b R P

theorem internal_capacity (ab : a ≠ b) (necessary : internalNecessity a b)
    (targets : internalTargets a b) : capacityPrinciple (internalTests a b) := by
  intro l
  refine fairTypical.mono
    (P := fun _ R => markCapacity R ∧ ∀ P, internalData a b R P → internalExtension a b R P)
    (Q := fun n R => ∀ P, internalTests a b n R P → supplies R P l)
    (fairTypical.meet (P := fun _ R => markCapacity R)
      (Q := fun _ R => ∀ P, internalData a b R P → internalExtension a b R P)
      fair_mark_capacity necessary) ?_
  intro n R h P hp
  have unique := internal_unique_mark ab h.1 hp
  obtain ⟨k,D,Q,pos,copies⟩ := targets n R P hp (internal_forced hp (h.2 P hp)) unique l
  exact reserve_copies_supply unique pos copies

def internalMasks : List (Fin d) → List (Fin d → Prop)
  | [] => [fun _ => False]
  | i :: rest => internalMasks rest ++ (internalMasks rest).map (fun M j => j = i ∨ M j)

theorem internal_masks_all (M : Fin d → Prop) : M ∈ internalMasks (List.finRange d) := by
  suffices ∀ l : List (Fin d), (∀ i, M i → i ∈ l) → M ∈ internalMasks l from
    this _ fun i _ => List.mem_finRange i
  intro l
  induction l generalizing M with
  | nil =>
    intro h
    have eq : M = fun _ => False := funext fun i => propext
      ⟨fun hi => List.not_mem_nil (h i hi),False.elim⟩
    simp [internalMasks,eq]
  | cons i rest ih =>
    intro h
    rw [internalMasks,List.mem_append,List.mem_map]
    by_cases hi : M i
    · right
      refine ⟨fun j => j ≠ i ∧ M j,ih _ (fun j hj =>
        (List.mem_cons.mp (h j hj.2)).resolve_left hj.1),?_⟩
      funext j
      by_cases e : j = i <;> simp [e,hi]
    left
    exact ih _ fun j hj => (List.mem_cons.mp (h j hj)).resolve_left (fun e => hi (e ▸ hj))

noncomputable def internalCondition (a b : Fin d) (T : Fin d → Formula) :=
  let blank := maskFormula T (fun _ => False)
  let full := maskFormula (fun i => dia (T i)) (fun i => i ≠ a ∧ i ≠ b)
  let sibling := fun M => impliesHere
    (somewhere (conj (neg blank) (conj (neg (T a)) (conj (neg (T b)) (maskFormula T M)))))
    (somewhere (conj (maskFormula T M) full))
  conj (allIndices (fun i => somewhere (T i)))
    (conj (globalBox (conj (impliesHere (T a) (maskFormula T (fun i => i = a)))
      (conj (impliesHere (T b) (maskFormula T (fun i => i = b)))
        (levelOr (conj blank (dia (T a)))
          (conj (neg blank) (conj (neg (dia (T a))) (neg (dia (T b)))))))))
      (andOver sibling (internalMasks (List.finRange d))))

noncomputable def internalGuard (a b : Fin d) (T : Fin d → Formula) (f : Formula) :=
  impliesHere (internalCondition a b T) f

theorem internal_condition_iff (a b : Fin d) (R : X → X → Prop)
    (V : Nat → X → Prop) (x : X) (T : Fin d → Formula) :
    holds R V (internalCondition a b T) x ↔ internalData a b R (fun i => holds R V (T i)) := by
  simp only [internalCondition,holds,all_indices_iff,somewhere_iff,implies_here_iff,
    level_or_iff,mask_formula_iff,iff_false,internalData,reaches,seesMask,and_over_iff,
    internal_masks_all,true_implies]

theorem internal_guard_tests (a b : Fin d) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    testsIn T (internalGuard a b T f) := by
  have blank := mask_formula_tests (T := T) (U := T) (fun _ => False) closed
  have full := mask_formula_tests (T := T) (U := fun i => dia (T i))
    (fun i => i ≠ a ∧ i ≠ b) (fun i => ⟨⟨i,rfl⟩,closed i⟩)
  have all := tests_all_indices (T := T) (f := fun i => somewhere (T i)) closed
  refine ⟨⟨all,⟨⟨closed a,mask_formula_tests _ closed⟩,⟨closed b,mask_formula_tests _ closed⟩,
    ⟨blank,⟨a,rfl⟩,closed a⟩,blank,⟨⟨a,rfl⟩,closed a⟩,⟨b,rfl⟩,closed b⟩,?_⟩,test⟩
  generalize internalMasks (List.finRange d) = l
  induction l with
  | nil => trivial
  | cons M _ ih =>
    exact ⟨⟨⟨blank,closed a,closed b,mask_formula_tests M closed⟩,
      mask_formula_tests M closed,full⟩,ih⟩

theorem internal_guard_fmp (ab : a ≠ b) (necessary : internalNecessity a b)
    (targets : internalTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (internalGuard a b T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (internalGuard a b T f) ∧ positiveImage D := by
  refine capacity_on_failures (internal_capacity ab necessary targets)
    (internal_guard_tests a b closed test) ?_ bad
  intro m D V x no
  apply (internal_condition_iff a b D V x T).mp
  exact (Classical.byContradiction no).1

end RandomKripke
