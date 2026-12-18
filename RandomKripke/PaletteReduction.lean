import RandomKripke.GuardedSystems

/-! Reduction to a single colouring with mutually exclusive labels.
No multiplicity or surjectivity condition is imposed on the target colouring.
The final disjoint-pair application takes a separate probability premise. -/

namespace RandomKripke
open Formula

def colourClasses {X : Type} {d : Nat} (c : X → Fin d) : Fin d → X → Prop :=
  fun i x => c x = i

def partitionTests (d : Nat) : Restriction d :=
  fun n _ P => 0 < n ∧ ∃ c : Fin n → Fin d, P = colourClasses c

def exclusiveTests (d : Nat) : Restriction d :=
  fun n _ P => 0 < n ∧ ∀ x i j, P i x → P j x → i = j

def paletteCopies (d : Nat) : LabelledEvent :=
  fun n R => 0 < n → ∀ c : Fin n → Fin d,
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (f : Fin k → Fin n),
      0 < k ∧ positiveImage D ∧ copyRows R (colourClasses c) D f

variable {d : Nat} {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
  {c : X → Fin d} {f : Y → X}

theorem palette_union_hits (copy : copyRows R (colourClasses c) D f)
    {P : X → Prop} (same : ∀ x y, c x = c y → (P x ↔ P y)) (u : Y) :
    reaches R P (f u) ↔ reaches D (fun z => P (f z)) u := by
  constructor
  · rintro ⟨x,edge,mem⟩
    obtain ⟨y,hit,eq⟩ := (copy (c x) u).mpr ⟨x,edge,rfl⟩
    exact ⟨y,hit,(same _ _ eq).mpr mem⟩
  rintro ⟨y,hit,mem⟩
  obtain ⟨x,edge,eq⟩ := (copy (c (f y)) u).mp ⟨y,hit,rfl⟩
  exact ⟨x,edge,(same _ _ eq).mpr mem⟩

theorem partition_supplies_palette (h : capacityPrinciple (partitionTests d)) :
    fairLimit (paletteCopies d) := by
  refine fairTypical.mono
    (P := fun n R => ∀ P, partitionTests d n R P → supplies R P 1)
    (Q := paletteCopies d) (h 1) ?_
  intro n G ok ne c
  obtain ⟨k,S,g,pos,cov,copy⟩ := ok (colourClasses c) ⟨ne,c,rfl⟩ 1
    (Nat.le_refl _) (fun _ => 0)
  obtain ⟨x,_⟩ := cov ⟨0,ne⟩
  exact ⟨k,S,g,Nat.zero_lt_of_lt x.isLt,pos,copy⟩

theorem some_rows_of_palette (h : ∀ d, fairLimit (paletteCopies d)) (l : List Nat) :
    fairLimit (someRows l) := by
  let b := (bitChoices l).length
  refine fairTypical.mono (P := paletteCopies b) (Q := someRows l) (h b) ?_
  rintro n G ok V ⟨x⟩
  obtain ⟨c,eq⟩ := code_memberships l V
  obtain ⟨k,S,g,ne,pos,copy⟩ := ok (Nat.zero_lt_of_lt x.isLt) c
  let W := fun i z => V i (g z)
  refine ⟨k,S,W,ne,pos,fun z => ⟨g z,?_⟩⟩
  suffices ∀ t : List Nat, (∀ i ∈ t, i ∈ l) →
      observeSame (rowBits t) G V (g z) S W z from this l (fun _ e => e)
  intro t
  induction t with
  | nil => simp [observeSame,rowBits]
  | cons j t ih =>
    intro inc a ha
    simp only [rowBits,List.mem_cons] at ha
    rcases ha with rfl | rfl | mem
    · exact Iff.rfl
    · exact palette_union_hits copy (P := V j)
        (fun u v e => (eq u v).mp e j (inc j List.mem_cons_self)) z
    exact ih (fun _ e => inc _ (List.mem_cons_of_mem _ e)) _ mem

theorem capacity_weaken {G H : Restriction d} (h : capacityPrinciple G)
    (incl : ∀ n R P, H n R P → G n R P) : capacityPrinciple H := by
  intro b
  refine fairTypical.mono (P := fun n R => ∀ P, G n R P → supplies R P b)
    (Q := fun n R => ∀ P, H n R P → supplies R P b) (h b) ?_
  exact fun _ _ ok P e => ok P (incl _ _ P e)

theorem fmp_iff_palette (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ d, fairLimit (paletteCopies d) := by
  constructor
  · intro h d
    apply partition_supplies_palette
    exact capacity_weaken ((fmp_iff_all_capacities u).mp h d) (fun _ _ _ e => e.1)
  exact fun h => (fmp_iff_some_rows u).mpr (some_rows_of_palette h)

theorem fmp_iff_exclusive (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ d, capacityPrinciple (exclusiveTests d) := by
  constructor
  · intro h d
    exact capacity_weaken ((fmp_iff_all_capacities u).mp h d) (fun _ _ _ e => e.1)
  intro h
  apply (fmp_iff_palette u).mpr
  intro d
  apply partition_supplies_palette
  apply capacity_weaken (h d)
  rintro n R P ⟨ne,c,rfl⟩
  exact ⟨ne,fun x i j hi hj => Eq.trans (Eq.symm hi) hj⟩

def disjointGuard (T : Fin 2 → Formula) (a : Formula) :=
  neg (conj (globalBox (neg (conj (T 0) (T 1)))) (neg a))

theorem disjoint_pair_fmp (rich : colouredPrinciple (exclusiveTests 2))
    {T : Fin 2 → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (disjointGuard T a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (disjointGuard T a) ∧ positiveImage S := by
  apply capacity_fmp (coloured_capacity rich) (T := T)
  · exact ⟨⟨closed 0,closed 1⟩,test⟩
  intro h
  apply bad
  refine fairTypical.mono
    (P := fun n R => ∀ V, exclusiveTests 2 n R (fun i => holds R V (T i)) →
      ∀ x, holds R V (disjointGuard T a) x)
    (Q := fun _ R => valid R (disjointGuard T a)) h ?_
  intro n G ok V x fail
  apply ok V _ x fail
  refine ⟨Nat.zero_lt_of_lt x.isLt,?_⟩
  intro y i j hi hj
  have e : i = 0 ∨ i = 1 := by omega
  have e' : j = 0 ∨ j = 1 := by omega
  rcases e with rfl | rfl <;> rcases e' with rfl | rfl
  · rfl
  · exact False.elim (fail.1 y ⟨hi,hj⟩)
  · exact False.elim (fail.1 y ⟨hj,hi⟩)
  · rfl

end RandomKripke
