import RandomKripke.TestAssignments

/-! A conditional reduction for one letter and two local tests. The
probabilistic table principle is a hypothesis, treated in the paper. -/

namespace RandomKripke
open Formula

variable {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}

def determinedTable (R : X → X → Prop) (P Q : X → Prop) :=
  ∀ x y, (P x ↔ P y) → (reaches R P x ↔ reaches R P y) → (Q x ↔ Q y)

def sameRow (R : X → X → Prop) (P Q : X → Prop)
    (D : Y → Y → Prop) (L M : Y → Prop) (x : X) (y : Y) :=
  (P x ↔ L y) ∧ (Q x ↔ M y) ∧ (reaches R P x ↔ reaches D L y) ∧
    (reaches R Q x ↔ reaches D M y)

def sameTable (R : X → X → Prop) (P Q : X → Prop)
    (D : Y → Y → Prop) (L M : Y → Prop) :=
  (∀ x, ∃ y, sameRow R P Q D L M x y) ∧ (∀ y, ∃ x, sameRow R P Q D L M x y)

def tablePrinciple := fairLimit (fun _ R => ∀ P Q, determinedTable R P Q →
  ∃ (k : Nat) (D : Fin k → Fin k → Prop) (L M : Fin k → Prop), positiveImage D ∧ sameTable R P Q D L M)

/-- Order the two operands by size, padding unused places by atom zero. -/
def twoOperands (p q : Formula) (i : Fin 2) := if i.val = 0 then p else q

theorem one_letter_row {d : Nat} {T : Fin d → Formula} (V : Nat → X → Prop)
    {a : Formula} (one : usesOnlyZero true a) (tests : testsIn T a)
    {x y : X} (letter : V 0 x ↔ V 0 y)
    (hits : ∀ i, reaches R (holds R V (T i)) x ↔ reaches R (holds R V (T i)) y) :
    holds R V a x ↔ holds R V a y := by
  induction a with
  | atom i => change i = 0 at one; subst i; exact letter
  | neg _ ih => exact not_congr (ih one tests)
  | conj _ _ ih jh => exact and_congr (ih one.1 tests.1) (jh one.2 tests.2)
  | globalBox => exact Iff.rfl
  | dia a =>
    obtain ⟨i,rfl⟩ := tests.1
    exact hits i

/-- A relation covering both frames need only match the hits of the
designated operand sets. The right hand sets are arbitrary initially. -/
theorem transport_rows {d : Nat} {T : Fin d → Formula} (V : Nat → X → Prop)
    (rel : X → Y → Prop) (left : ∀ x, ∃ y, rel x y) (right : ∀ y, ∃ x, rel x y)
    (letter : ∀ x x' y, rel x y → rel x' y → (V 0 x ↔ V 0 x'))
    (B : Fin d → Y → Prop)
    (agree : ∀ i x y, rel x y → ((holds R V (T i) x ↔ B i y) ∧
      (reaches R (holds R V (T i)) x ↔ reaches D (B i) y)))
    {a : Formula} (one : usesOnlyZero true a) (tests : testsIn T a)
    {x : X} {y : Y} (xy : rel x y) :
    holds R V a x ↔ holds D (fun j z => ∃ u, rel u z ∧ V j u) a y := by
  induction a generalizing x y with
  | atom i =>
    change i = 0 at one
    subst i
    exact ⟨fun h => ⟨x,xy,h⟩,fun ⟨u,hu,h⟩ => (letter x u y xy hu).mpr h⟩
  | neg _ ih => exact not_congr (ih one tests xy)
  | conj _ _ ih jh => exact and_congr (ih one.1 tests.1 xy) (jh one.2 tests.2 xy)
  | globalBox _ ih =>
    constructor
    · intro h v
      obtain ⟨u,hu⟩ := right v
      exact (ih one.2 tests hu).mp (h _)
    intro h u
    obtain ⟨v,hv⟩ := left u
    exact (ih one.2 tests hv).mpr (h _)
  | dia a ih =>
    obtain ⟨⟨i,rfl⟩,sub⟩ := tests
    apply (agree i x y xy).2.trans
    apply exists_congr
    intro v
    obtain ⟨u,hu⟩ := right v
    exact and_congr Iff.rfl ((agree i u v hu).1.symm.trans (ih one sub hu))

theorem letter_or_constant {P A : X → Prop}
    (dep : ∀ x y, (A x ↔ A y) → (P x ↔ P y)) :
    (∀ x y, (P x ↔ P y) → (A x ↔ A y)) ∨ (∀ x y, P x ↔ P y) := by
  classical
  by_cases h : ∀ x y, (P x ↔ P y) → (A x ↔ A y)
  · exact Or.inl h
  obtain ⟨x,h⟩ := Classical.not_forall.mp h
  obtain ⟨y,h⟩ := Classical.not_forall.mp h
  obtain ⟨e,diff⟩ := Classical.not_imp.mp h
  have all (z) : P z ↔ P x := by
    by_cases he : A z ↔ A x
    · exact dep z x he
    have hy : A z ↔ A y := by grind
    exact (dep z y hy).trans e.symm
  exact Or.inr fun i j => (all i).trans (all j).symm


def coveredTables (R : X → X → Prop) :=
  ∀ P Q, determinedTable R P Q →
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (L M : Fin k → Prop),
      positiveImage D ∧ sameTable R P Q D L M

theorem constant_reach (step : twoSteps R) {P : X → Prop}
    (constant : ∀ x y, P x ↔ P y) (x : X) :
    reaches R P x ↔ P x := by
  obtain ⟨z,e,_⟩ := step x x
  exact ⟨fun ⟨w,_,h⟩ => (constant w x).mp h,fun h => ⟨z,e,(constant x z).mp h⟩⟩

theorem pair_failure (step : twoSteps R) (cov : coveredTables R)
    {p q a : Formula} (op : usesOnlyZero true p) (oq : usesOnlyZero true q)
    (flat : testsIn (fun _ : Fin 0 => p) p) (sub : testsIn (fun _ : Fin 1 => p) q)
    (one : usesOnlyZero true a) (tests : testsIn (twoOperands p q) a)
    (V : Nat → X → Prop) (x : X) (bad : ¬ holds R V a x) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ ¬ valid D a := by
  let A := holds R V p
  let B := holds R V q
  have dep (i j) (h : V 0 i ↔ V 0 j) : A i ↔ A j :=
    one_letter_row V op flat h (fun z => Fin.elim0 z)
  have second (i j) (h : V 0 i ↔ V 0 j) (e : reaches R A i ↔ reaches R A j) :
      B i ↔ B j := one_letter_row V oq sub h (fun _ => e)
  have get : ∃ P, determinedTable R P B ∧
      (∀ i j, (P i ↔ P j) → (V 0 i ↔ V 0 j)) ∧
      ((∀ i, A i ↔ P i) ∨ (∀ i, A i ↔ A x)) := by
    rcases letter_or_constant dep with ref | const
    · exact ⟨A,fun i j h => second i j (ref i j h),ref,Or.inl fun _ => Iff.rfl⟩
    refine ⟨V 0,?_,fun _ _ h => h,Or.inr fun i => const i x⟩
    intro i j h _
    exact second i j h ((constant_reach step const i).trans
      ((const i j).trans (constant_reach step const j).symm))
  obtain ⟨P,det,ref,cases⟩ := get
  obtain ⟨k,D,L,M,pos,h1,h2⟩ := cov P B det
  let rel := sameRow R P B D L M
  obtain ⟨y,xy⟩ := h1 x
  have ds : twoSteps D := centre_two_steps (Classical.byContradiction fun h =>
    pos (fair_noncentral_zero D h))
  have ltr (i j z) (hi : rel i z) (hj : rel j z) : V 0 i ↔ V 0 j :=
    ref i j (hi.1.trans hj.1.symm)
  have first : ∃ N : Fin k → Prop, ∀ i z, rel i z →
      ((A i ↔ N z) ∧ (reaches R A i ↔ reaches D N z)) := by
    rcases cases with eq | fixed
    · have he : A = P := funext fun i => propext (eq i)
      exact ⟨L,fun i z h => by rw [he]; exact ⟨h.1,h.2.2.1⟩⟩
    refine ⟨fun _ => A x,fun i z _ => ⟨fixed i,?_⟩⟩
    exact (constant_reach step (fun u v => (fixed u).trans (fixed v).symm) i).trans
      ((fixed i).trans (constant_reach ds (P := fun _ => A x) (fun _ _ => Iff.rfl) z).symm)
  obtain ⟨N,hn⟩ := first
  let C := fun r : Fin 2 => if r.val = 0 then N else M
  have agree (r : Fin 2) (i z) (h : rel i z) :
      (holds R V (twoOperands p q r) i ↔ C r z) ∧
      (reaches R (holds R V (twoOperands p q r)) i ↔ reaches D (C r) z) := by
    by_cases e : r.val = 0
    · simp only [twoOperands,C,ite_eq_left e]
      exact hn i z h
    simp only [twoOperands,C,ite_eq_right e]
    exact ⟨h.2.1,h.2.2.2⟩
  exact ⟨k,D,pos,fun h => bad ((transport_rows V rel h1 h2 ltr C agree one tests xy).mpr
    (h _ _))⟩

theorem two_test_fmp_of_tables (cover : tablePrinciple)
    {p q a : Formula} (op : usesOnlyZero true p) (oq : usesOnlyZero true q)
    (flat : testsIn (fun _ : Fin 0 => p) p) (sub : testsIn (fun _ : Fin 1 => p) q)
    (one : usesOnlyZero true a) (tests : testsIn (twoOperands p q) a)
    (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply fairTypical.mono (P := fun _ R => twoSteps R ∧ coveredTables R)
    (Q := fun _ R => valid R a)
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => coveredTables R)
      fair_two_steps cover)
  intro n R h V x
  apply Classical.byContradiction
  intro fail
  obtain ⟨k,D,pos,ref⟩ := pair_failure h.1 h.2 op oq flat sub one tests V x fail
  have hk : 0 < k := by
    obtain ⟨_,e⟩ := Classical.not_forall.mp ref
    obtain ⟨i,_⟩ := Classical.not_forall.mp e
    exact Nat.zero_lt_of_lt i.isLt
  exact no ⟨k,D,(positive_image_iff D hk).mp pos,ref,pos⟩


end RandomKripke
