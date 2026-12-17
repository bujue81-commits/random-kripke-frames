import RandomKripke.ThreeBlocks

/-! A single letter separates almost-sure validity from the proposed
characteristic-formula basis. The global constraint has a double-box variant. -/

namespace RandomKripke
open Formula

def forkA := atom 0
def forkC := conj (neg forkA) (neg (dia forkA))
def forkD := conj (neg forkA) (conj (dia forkA) (neg (dia forkC)))
def noInternal (a : Formula) := neg (conj a (dia a))
def forkConstraint :=
  conj (noInternal forkA) (conj (noInternal forkC) (noInternal forkD))
def forkFormula (u : Bool) := neg (everywhere u forkConstraint)

theorem fork_one_letter (u : Bool) : usesOnlyZero u (forkFormula u) := by
  cases u <;> simp [forkFormula,everywhere,boxHere,forkConstraint,noInternal,
    forkD,forkC,forkA,usesOnlyZero]

theorem fork_to_blocks {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)
    (h : ∀ x, holds R V forkConstraint x) : blockWitness R := by
  refine ⟨holds R V forkA,holds R V forkC,holds R V forkD,?_,?_,?_,?_,?_⟩
  · exact fun _ ha hc => hc.1 ha
  · exact fun x hx y hy e => (h x).1 ⟨hx,y,e,hy⟩
  · rintro x hx y (hy | hy) e
    · exact hx.2 ⟨y,e,hy⟩
    · exact (h x).2.1 ⟨hx,y,e,hy⟩
  · exact fun x hx y hy e => (h x).2.2 ⟨hx,y,e,hy⟩
  · intro x na nc nd
    have ha : holds R V (dia forkA) x := Classical.byContradiction (fun he => nc ⟨na,he⟩)
    have hc : holds R V (dia forkC) x := Classical.byContradiction (fun he => nd ⟨na,ha,he⟩)
    obtain ⟨y,hy,hya⟩ := ha
    obtain ⟨z,hz,hzc⟩ := hc
    exact ⟨⟨y,hya,hy⟩,z,hzc,hz⟩

theorem fork_almost_sure (u : Bool) : fairFormula (forkFormula u) := by
  apply fairTypical.mono
    (P := fun _ R => twoSteps R ∧ ¬ blockWitness R)
    (Q := fun _ R => valid R (forkFormula u))
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => ¬ blockWitness R)
      fair_two_steps fair_no_blocks)
  intro n R h V x he
  exact h.2 (fork_to_blocks R V ((everywhere_iff R V x u (fun _ => h.1) _).mp he))

inductive ForkPoint where
  | hub | first | second | third | ray (i : Nat)
  deriving DecidableEq

open ForkPoint

def forkEdge : ForkPoint → ForkPoint → Prop
  | hub, _ => True
  | first, y => y = hub ∨ y = second
  | second, y => y = hub ∨ y = third
  | third, y => y = hub ∨ y = first
  | ray 0, y => y = hub ∨ y = first ∨ y = second
  | ray (i+1), y => y = hub ∨ y = ray i

theorem fork_centre (x : ForkPoint) : forkEdge x hub := by
  cases x with
  | ray i => cases i <;> exact Or.inl rfl
  | hub => trivial
  | _ => exact Or.inl rfl

theorem fork_two_steps : twoSteps forkEdge :=
  fun x _ => ⟨hub,fork_centre x,True.intro⟩

def forkRed : ForkPoint → Prop
  | third => True
  | ray n => n%2 = 0
  | _ => False

def forkVal (_ : Nat) := forkRed

theorem sees_red (x : ForkPoint) :
    holds forkEdge forkVal (dia forkA) x ↔ ¬ forkRed x ∧ x ≠ first := by
  change (∃ y, forkEdge x y ∧ forkRed y) ↔ _
  cases x with
  | hub => exact iff_of_true ⟨third,True.intro,True.intro⟩ (by simp [forkRed])
  | first | second | third => simp [forkEdge,forkRed,or_and_right,exists_or]
  | ray i =>
    cases i <;> simp [forkEdge,forkRed,or_and_right,exists_or]
    omega

theorem fork_C_exact (x : ForkPoint) :
    holds forkEdge forkVal forkC x ↔ x = first := by
  change (¬forkRed x) ∧ ¬holds forkEdge forkVal (dia forkA) x ↔ _
  rw [sees_red]
  by_cases hx : x = first
  · simp [hx,forkRed]
  · simp [hx]

theorem fork_D_exact (x : ForkPoint) :
    holds forkEdge forkVal forkD x ↔ x = second ∨ ∃ i, x = ray i ∧ i%2 = 1 := by
  change (¬forkRed x) ∧ holds forkEdge forkVal (dia forkA) x ∧
    ¬ (∃ y, forkEdge x y ∧ holds forkEdge forkVal forkC y) ↔ _
  simp only [sees_red,fork_C_exact,exists_eq_right]
  cases x with
  | ray i =>
    cases i <;> simp [forkEdge,forkRed]
  | _ => simp [forkEdge,forkRed]

theorem fork_constraint_holds (x : ForkPoint) : holds forkEdge forkVal forkConstraint x := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hx,ha⟩
    exact ((sees_red x).mp ha).1 hx
  · rintro ⟨hx,y,e,hy⟩
    rw [(fork_C_exact x).mp hx,(fork_C_exact y).mp hy] at e
    simp [forkEdge] at e
  · rintro ⟨hx,y,e,hy⟩
    rw [fork_D_exact] at hx hy
    rcases hx with rfl | ⟨i,rfl,hi⟩
    · rcases hy with rfl | ⟨j,rfl,_⟩ <;> simp [forkEdge] at e
    · cases i with
      | zero => contradiction
      | succ i =>
        rcases hy with rfl | ⟨j,rfl,hj⟩ <;> simp [forkEdge] at e
        omega

theorem fork_refutes (u : Bool) : ¬ valid forkEdge (forkFormula u) :=
  fun h => h forkVal hub
    ((everywhere_iff _ _ _ u (fun _ => fork_two_steps) _).mpr fork_constraint_holds)

end RandomKripke
