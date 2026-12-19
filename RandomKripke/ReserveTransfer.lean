import RandomKripke.ReserveGuard

/-! The probability input is separated into two propositions. An image
only needs a copy of each row for each label, with the mark exempt.
No preservation of the sample's auxiliary colouring is assumed. -/
namespace RandomKripke
open Formula
variable {d n k : Nat} {a b : Fin d} {X Y : Type}

def reserveRecord (R : X → X → Prop) (P : Fin d → X → Prop) (x : X) :=
  ((fun i => P i x), fun i => reaches R (P i) x)

def reserveCopies (b : Fin d) (R : X → X → Prop) (P : Fin d → X → Prop)
    (D : Y → Y → Prop) (Q : Fin d → Y → Prop) (l : Nat) :=
  (∀ y, ∃ x, reserveRecord R P x = reserveRecord D Q y) ∧
  (∀ x, ∃ y, reserveRecord R P x = reserveRecord D Q y) ∧
  ∃ label : Y → Nat, ∀ x, ¬ P b x → ∀ i < l,
    ∃ y, reserveRecord R P x = reserveRecord D Q y ∧ label y = i

/-- First probability input. No invalid support occurs with high probability,
uniformly over assignments at a fixed number of tests. -/
def reserveNecessity (a b : Fin d) :=
  fairLimit (fun _ R => ∀ P, reserveData a b R P → reservePass a b R P)

/-- Second probability input. Any passing support has fixed positive images
with arbitrarily many copies per non-mark row. -/
def reserveTargets (a b : Fin d) :=
  ∀ n (R : Fin n → Fin n → Prop) P, reserveData a b R P → reservePass a b R P →
    ∀ l, ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin d → Fin k → Prop), positiveImage D ∧ reserveCopies b R P D Q l

theorem reserve_copies_supply {R : Fin n → Fin n → Prop} {P : Fin d → Fin n → Prop}
    {D : Fin k → Fin k → Prop} {Q : Fin d → Fin k → Prop} {l : Nat}
    (unique : ∀ x y, P b x → P b y → x = y)
    (pos : positiveImage D) (copies : reserveCopies b R P D Q l) : supplies R P l := by
  classical
  obtain ⟨back,forward,label,many⟩ := copies
  intro m le c
  let same := fun x y => reserveRecord R P x = reserveRecord D Q y
  let wanted := fun x y => same x y ∧ (c x).val = label y
  have pick (y) : ∃ x, same x y ∧ ((∃ z, wanted z y) → (c x).val = label y) := by
    by_cases h : ∃ z, wanted z y
    · obtain ⟨z,e,hz⟩ := h
      exact ⟨z,e,fun _ => hz⟩
    obtain ⟨x,hx⟩ := back y
    exact ⟨x,hx,fun h' => False.elim (h h')⟩
  let f := fun y => Classical.choose (pick y)
  have info (y) := Classical.choose_spec (pick y)
  have eq (y) : reserveRecord R P (f y) = reserveRecord D Q y := (info y).1
  have mem (y i) : P i (f y) = Q i y :=
    congrFun (congrArg Prod.fst (eq y)) i
  refine ⟨k,D,f,pos,?_,?_⟩
  · intro x
    by_cases h : P b x
    · obtain ⟨y,hy⟩ := forward x
      have u : P b x = Q b y := congrFun (congrArg Prod.fst hy) b
      exact ⟨y,congrArg c (unique _ _ ((mem y b).mpr (u.mp h)) h)⟩
    obtain ⟨y,hy,e⟩ := many x h (c x).val (Nat.lt_of_lt_of_le (c x).isLt le)
    exact ⟨y,Fin.ext (((info y).2 ⟨x,hy,e.symm⟩).trans e)⟩
  intro i y
  have sameP : (fun z => P i (f z)) = Q i := funext fun z => mem z i
  rw [sameP]
  exact Iff.of_eq (congrFun (congrArg Prod.snd (eq y)) i).symm

theorem reserve_capacity (ab : a ≠ b) (necessary : reserveNecessity a b)
    (targets : reserveTargets a b) : capacityPrinciple (reserveTests a b) := by
  intro l
  refine fairTypical.mono
    (P := fun _ R => markCapacity R ∧ ∀ P, reserveData a b R P → reservePass a b R P)
    (Q := fun n R => ∀ P, reserveTests a b n R P → supplies R P l)
    (fairTypical.meet (P := fun _ R => markCapacity R)
      (Q := fun _ R => ∀ P, reserveData a b R P → reservePass a b R P)
      fair_mark_capacity necessary) ?_
  intro n R h P hp
  obtain ⟨k,D,Q,pos,copies⟩ := targets n R P hp (h.2 P hp) l
  exact reserve_copies_supply (reserve_unique_mark ab h.1 hp) pos copies

theorem reserve_guard_fmp (ab : a ≠ b) (necessary : reserveNecessity a b)
    (targets : reserveTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (bad : ¬ fairFormula (reserveGuard a b T f)) :
    ∃ (m : Nat) (D : Fin m → Fin m → Prop), validatesTheory D fairFormula ∧
      ¬ valid D (reserveGuard a b T f) ∧ positiveImage D := by
  refine capacity_on_failures (reserve_capacity ab necessary targets)
    (reserve_guard_tests a b closed test) ?_ bad
  intro m D V x no
  apply (reserve_condition_iff a b D V x T).mp
  exact (Classical.byContradiction no).1

end RandomKripke
