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

/-- Common to the two proofs. All complete frames with one or two
points validate every almost sure formula. -/
theorem complete_pair_fair {n : Nat} {S : Fin n → Fin n → Prop}
    (all : ∀ x y, S x y) (z v : Fin n) (hv : ∀ y, y = z ∨ y = v)
    {a : Formula} (ha : fairFormula a) : valid S a := by
  let g : Option (Fin 1) → Fin n := fun i => match i with
    | none => z
    | some _ => v
  have filled (x y) : fill (cycle 1) (some 0) x y := by
    cases y with
    | none => left; cases x <;> simp [cycle]
    | some i => exact Or.inr (congrArg some (Subsingleton.elim i 0))
  have onto (y) : ∃ x, g x = y := by
    rcases hv y with h | h
    · exact ⟨none,h.symm⟩
    · exact ⟨some 0,h.symm⟩
  have map : mapsOnto (fill (cycle 1) (some 0)) S g := by
    refine ⟨onto,fun x y => ⟨?_,fun _ => all _ _⟩⟩
    intro _
    obtain ⟨z,hz⟩ := onto y
    exact ⟨z,filled x z,hz⟩
  exact image_valid map (frequent_repair_valid (repairs_frequent 1 (by decide) 0) ha)

theorem initial_collision {n : Nat} (a : Nat → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ a i = a j := by
  apply Classical.byContradiction
  intro h
  have hd := mapped_nodup _ (List.nodup_finRange (n+1)) (fun i => a i.val) (by
    intro i j e
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with hl | he | hg
    · exact False.elim (h ⟨_,_,hl,by omega,e⟩)
    · exact he
    · exact False.elim (h ⟨_,_,hg,by omega,e.symm⟩))
  have le := hd.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  simp at le
  omega

end RandomKripke
