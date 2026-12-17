import RandomKripke.TwoTestTables

/-! Arbitrarily many letters. Reduce a restricted finite model property
to the supply of distinct copies of a test row. The probability estimate
for comparable test sets is a separate hand argument. -/

namespace RandomKripke
open Formula

variable {d m : Nat}

def copyRows {X Y : Type} (R : X → X → Prop) (P : Fin d → X → Prop)
    (D : Y → Y → Prop) (f : Y → X) :=
  ∀ i y, reaches D (fun z => P i (f z)) y ↔ reaches R (P i) (f y)

/-- Each old colour must occur on at least one new point. The labelling
need not cover all old points of a colour. -/
def supplies (R : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop) (b : Nat) :=
  ∀ (l : Nat), l ≤ b → ∀ c : Fin m → Fin l,
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (f : Fin k → Fin m),
      positiveImage D ∧ (∀ x, ∃ y, c (f y) = c x) ∧ copyRows R P D f

def comparableTests {X : Type} (P : Fin 2 → X → Prop) :=
  (∀ x, P 0 x → P 1 x) ∨ (∀ x, P 1 x → P 0 x)

abbrev Restriction (d : Nat) :=
  (m : Nat) → (Fin m → Fin m → Prop) → (Fin d → Fin m → Prop) → Prop

def capacityPrinciple (G : Restriction d) :=
  ∀ b, fairLimit (fun n R => ∀ P, G n R P → supplies R P b)

def comparableRestriction : Restriction 2 := fun _ _ P => comparableTests P

theorem copy_by_parts {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {T : Fin d → Formula} (V : Nat → X → Prop) (f : Y → X)
    (hits : copyRows R (fun i => holds R V (T i)) D f)
    {a : Formula} (tests : testsIn T a)
    (cov : ∀ x, ∃ y, ∀ b ∈ parts a, holds R V b (f y) ↔ holds R V b x)
    (y : Y) : holds D (fun i z => V i (f z)) a y ↔ holds R V a (f y) := by
  induction a generalizing y with
  | atom => exact Iff.rfl
  | neg a ih =>
    apply not_congr
    apply ih tests _ y
    intro x
    obtain ⟨z,h⟩ := cov x
    exact ⟨z,fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  | conj a b ih jh =>
    refine and_congr (ih tests.1 ?_ y) (jh tests.2 ?_ y)
    · intro x
      obtain ⟨z,h⟩ := cov x
      exact ⟨z,fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))⟩
    intro x
    obtain ⟨z,h⟩ := cov x
    exact ⟨z,fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))⟩
  | globalBox a ih =>
    have sub (x) : ∃ z, ∀ b ∈ parts a, holds R V b (f z) ↔ holds R V b x := by
      obtain ⟨z,h⟩ := cov x
      exact ⟨z,fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    constructor
    · intro h x
      obtain ⟨z,hz⟩ := sub x
      exact (hz a (self_part a)).mp ((ih tests sub z).mp (h _))
    exact fun h z => (ih tests sub z).mpr (h _)
  | dia a ih =>
    obtain ⟨⟨i,eq⟩,ha⟩ := tests
    have sub (x) : ∃ z, ∀ b ∈ parts a, holds R V b (f z) ↔ holds R V b x := by
      obtain ⟨z,h⟩ := cov x
      exact ⟨z,fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    have e := hits i y
    simp only [eq] at e
    exact Iff.trans (exists_congr (fun z => and_congr Iff.rfl (ih ha sub z))) e

theorem supplied_failure {R : Fin m → Fin m → Prop} {a : Formula}
    {T : Fin d → Formula} (tests : testsIn T a) (V : Nat → Fin m → Prop)
    (x : Fin m) (bad : ¬ holds R V a x)
    (enough : supplies R (fun i => holds R V (T i)) (2^(parts a).length)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := by
  obtain ⟨l,le,c,_,agree⟩ := type_index R V (parts a)
  obtain ⟨k,D,f,pos,cover,hits⟩ := enough l le c
  have cov (u) : ∃ v, ∀ b ∈ parts a, holds R V b (f v) ↔ holds R V b u := by
    obtain ⟨v,e⟩ := cover u
    exact ⟨v,agree _ _ e⟩
  obtain ⟨y,hy⟩ := cov x
  refine ⟨k,D,(positive_image_iff _ (Nat.zero_lt_of_lt y.isLt)).mp pos,?_,pos⟩
  exact fun h => bad ((hy a (self_part a)).mp ((copy_by_parts V f hits tests cov y).mp (h _ _)))

theorem capacity_fmp {G : Restriction d} (enough : capacityPrinciple G)
    {a : Formula} {T : Fin d → Formula} (tests : testsIn T a)
    (bad : ¬ fairLimit (fun m R => ∀ V, G m R (fun i => holds R V (T i)) →
      ∀ x, holds R V a x)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply fairTypical.mono
    (P := fun m R => ∀ P, G m R P → supplies R P (2^(parts a).length))
    (Q := fun m R => ∀ V, G m R (fun i => holds R V (T i)) → ∀ x, holds R V a x)
    (enough _)
  intro m R all V h x
  apply Classical.byContradiction
  exact fun fail => no (supplied_failure tests V x fail (all _ h))

theorem comparable_fmp (enough : capacityPrinciple comparableRestriction)
    {a : Formula} {T : Fin 2 → Formula} (tests : testsIn T a)
    (nested : ∀ (m : Nat) (R : Fin m → Fin m → Prop) V x, ¬ holds R V a x →
      comparableTests (fun i => holds R V (T i))) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := by
  apply capacity_fmp enough tests
  intro limit
  apply bad
  apply fairTypical.mono
    (P := fun _ R => ∀ V, comparableTests (fun i => holds R V (T i)) →
      ∀ x, holds R V a x) (Q := fun _ R => valid R a) limit
  intro m R h V x
  apply Classical.byContradiction
  exact fun fail => fail (h V (nested m R V x fail) x)


/-- Row equality includes every membership, every hit, and one auxiliary
colour. The two sides may have different numbers of points. -/
def colourRow {X Y : Type} {l : Nat} (R : X → X → Prop) (P : Fin d → X → Prop)
    (c : X → Fin l) (D : Y → Y → Prop) (Q : Fin d → Y → Prop) (u : Y → Fin l)
    (x : X) (y : Y) :=
  c x = u y ∧ ∀ i, (P i x ↔ Q i y) ∧ (reaches R (P i) x ↔ reaches D (Q i) y)

def colouredPrinciple (G : Restriction d) :=
  ∀ b, fairLimit (fun n R => ∀ P, G n R P →
    ∀ l, l ≤ b → ∀ c : Fin n → Fin l,
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin d → Fin k → Prop)
      (u : Fin k → Fin l), positiveImage D ∧
      (∀ x, ∃ y, colourRow R P c D Q u x y) ∧
      (∀ y, ∃ x, colourRow R P c D Q u x y))

theorem coloured_capacity {G : Restriction d} (rich : colouredPrinciple G) :
    capacityPrinciple G := by
  classical
  intro b
  unfold colouredPrinciple at rich
  specialize rich b
  refine fairTypical.mono (Q := fun m R => ∀ P, G m R P → supplies R P b) rich ?_
  intro n R h P ok l le c
  obtain ⟨k,D,Q,u,pos,left,right⟩ := h P ok l le c
  let f := fun y => Classical.choose (right y)
  have eq (y) : colourRow R P c D Q u (f y) y := Classical.choose_spec (right y)
  refine ⟨k,D,f,pos,?_,?_⟩
  · intro x
    obtain ⟨y,e⟩ := left x
    exact ⟨y,(eq y).1.trans e.1.symm⟩
  intro i y
  have he : (fun z => P i (f z)) = Q i :=
    funext fun z => propext ((eq z).2 i).1
  rw [he]
  exact ((eq y).2 i).2.symm

/-- A syntactic guard for the unrestricted-letter fragment. -/
def inclusionGuard (T : Fin 2 → Formula) (a : Formula) :=
  neg (conj (globalBox (neg (conj (T 0) (neg (T 1))))) (neg a))

theorem guard_comparable {X : Type} {T : Fin 2 → Formula} {a : Formula}
    (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (bad : ¬ holds R V (inclusionGuard T a) x) :
    comparableTests (fun i => holds R V (T i)) := by
  have h := Classical.byContradiction bad
  left
  intro y hy
  exact Classical.byContradiction fun no => h.1 y ⟨hy,no⟩

theorem guarded_pair_fmp (rich : colouredPrinciple comparableRestriction)
    {a : Formula} {T : Fin 2 → Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (inclusionGuard T a)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (inclusionGuard T a) ∧ positiveImage D := by
  apply comparable_fmp (T := T) (coloured_capacity rich) _ _ bad
  · exact ⟨⟨closed 0,closed 1⟩,test⟩
  exact fun _ R V x => guard_comparable R V x



def outsideSeparates {X : Type} (R : X → X → Prop) (P : Fin 2 → X → Prop) :=
  ∃ x, ¬ P 0 x ∧ ¬ P 1 x ∧ ¬ (reaches R (P 0) x ↔ reaches R (P 1) x)

def coveredPairs : Restriction 2 :=
  fun _ R P => comparableTests P ∨ outsideSeparates R P

theorem covered_pair_fmp (rich : colouredPrinciple coveredPairs)
    {a : Formula} {T : Fin 2 → Formula} (tests : testsIn T a)
    (bad : ¬ fairLimit (fun m R => ∀ V,
      coveredPairs m R (fun i => holds R V (T i)) → ∀ x, holds R V a x)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D :=
  capacity_fmp (coloured_capacity rich) tests bad


end RandomKripke
