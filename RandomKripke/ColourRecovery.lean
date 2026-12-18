import RandomKripke.LocalRuleReduction

/-! Colour recovery from one step and iterated identification of equal rows.
Only the probabilistic corollary at the end needs a hypothesis. -/

namespace RandomKripke

variable {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop} {m n : Nat}

/-- Equality of the sets of successor colours determines the source colour. -/
def recoverable (R : X → X → Prop) (c : X → Y) :=
  ∀ x y, (∀ i, reaches R (fun z => c z = i) x ↔ reaches R (fun z => c z = i) y) →
    c x = c y

def constantColours (R : X → X → Prop) (m : Nat) :=
  ∀ c : X → Fin m, recoverable R c → ∀ x y, c x = c y

/-- The first moment estimate is proved separately in the research note. -/
def recoveryLimit := ∀ m, fairLimit (fun _ R => constantColours R m)

/-- At stage zero all points are separate. At each step compare the sets
of successor classes at the preceding stage. -/
def mergeAt (R : X → X → Prop) : Nat → X → X → Prop
  | 0 => Eq
  | k+1 => fun x y => ∀ z, reaches R (mergeAt R k z) x ↔ reaches R (mergeAt R k z) y

def fullyMerged (R : X → X → Prop) := ∃ k, ∀ x y, mergeAt R k x y

theorem merge_equivalence (R : X → X → Prop) (k : Nat) : Equivalence (mergeAt R k) := by
  cases k with
  | zero => exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  | succ k =>
    exact ⟨fun _ _ => Iff.rfl,fun h z => (h z).symm,fun a b z => (a z).trans (b z)⟩

theorem merge_grows (R : X → X → Prop) (k : Nat) {x y : X}
    (h : mergeAt R k x y) : mergeAt R (k+1) x y := by
  induction k generalizing x y with
  | zero =>
    change x = y at h
    exact h ▸ (merge_equivalence R 1).refl x
  | succ k ih =>
    have lift (u v z : X) (eq : mergeAt R (k+1) u v)
        (hit : reaches R (mergeAt R (k+1) z) u) :
        reaches R (mergeAt R (k+1) z) v := by
      obtain ⟨w,e,zw⟩ := hit
      obtain ⟨a,f,wa⟩ := (eq w).mp ⟨w,e,(merge_equivalence R k).refl w⟩
      exact ⟨a,f,(merge_equivalence R (k+1)).trans zw (ih wa)⟩
    exact fun z => ⟨lift x y z h,lift y x z ((merge_equivalence R (k+1)).symm h)⟩

theorem merge_monotone (R : X → X → Prop) {k l : Nat} (le : k ≤ l) {x y : X}
    (h : mergeAt R k x y) : mergeAt R l x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact merge_grows R _ ih

theorem recovery_constant_on_merges {c : X → Y} (hc : recoverable R c) (k : Nat)
    {x y : X} (h : mergeAt R k x y) : c x = c y := by
  induction k generalizing x y with
  | zero => exact congrArg c h
  | succ k ih =>
    have lift (u v : X) (eq : mergeAt R (k+1) u v) (i : Y)
        (hit : reaches R (fun z => c z = i) u) : reaches R (fun z => c z = i) v := by
      obtain ⟨w,e,rfl⟩ := hit
      obtain ⟨a,f,wa⟩ := (eq w).mp ⟨w,e,(merge_equivalence R k).refl w⟩
      exact ⟨a,f,(ih wa).symm⟩
    exact hc x y fun i => ⟨lift _ _ h i,lift _ _ ((merge_equivalence R (k+1)).symm h) i⟩

theorem merged_constant (h : fullyMerged R) (b : Nat) : constantColours R b := by
  obtain ⟨k,all⟩ := h
  exact fun _ ok x y => recovery_constant_on_merges ok k (all x y)

theorem common_merge_stage (R : Fin n → Fin n → Prop) :
    ∃ k, ∀ x y, (∃ l, mergeAt R l x y) → mergeAt R k x y := by
  classical
  let pairs := (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x,y)
  have ex (l : List (Fin n × Fin n)) : ∃ k, ∀ p ∈ l,
      (∃ j, mergeAt R j p.1 p.2) → mergeAt R k p.1 p.2 := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨k,ok⟩ := ih
      by_cases t : ∃ j, mergeAt R j a.1 a.2
      · obtain ⟨j,h⟩ := t
        refine ⟨max j k,?_⟩
        intro p mem s
        rcases List.mem_cons.mp mem with rfl | rest
        · exact merge_monotone R (Nat.le_max_left _ _) h
        exact merge_monotone R (Nat.le_max_right _ _) (ok _ rest s)
      refine ⟨k,?_⟩
      intro p mem s
      rcases List.mem_cons.mp mem with rfl | rest
      · exact False.elim (t s)
      exact ok _ rest s
  obtain ⟨k,ok⟩ := ex pairs
  refine ⟨k,fun x y => ok (x,y) ?_⟩
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩

theorem constant_iff_merged (R : Fin n → Fin n → Prop) :
    constantColours R n ↔ fullyMerged R := by
  classical
  refine ⟨?_,fun h => merged_constant h n⟩
  intro constant
  obtain ⟨k,ok⟩ := common_merge_stage R
  let E := mergeAt R k
  have eq : Equivalence E := merge_equivalence R k
  let select := fun P : Fin n → Prop => fun h : ∃ z, P z => Classical.choose h
  let c := fun x => select (E x) ⟨x,eq.refl x⟩
  have self (x) : E x (c x) := Classical.choose_spec (show ∃ z, E x z from ⟨x,eq.refl x⟩)
  have same (x y) : E x y ↔ c x = c y := by
    constructor
    · intro h
      have e : E x = E y := by
        funext z
        exact propext ⟨fun f => eq.trans (eq.symm h) f,fun f => eq.trans h f⟩
      unfold c
      congr 1
    intro h
    exact eq.trans (self x) (by rw [h]; exact eq.symm (self y))
  have recov : recoverable R c := by
    intro x y agree
    apply (same _ _).mp
    apply ok
    refine ⟨k+1,?_⟩
    intro z
    have e : E z = (fun a => c a = c z) := funext fun a => propext ((same z a).trans eq_comm)
    change reaches R (E z) x ↔ reaches R (E z) y
    rw [e]
    exact agree _
  exact ⟨k,fun x y => (same _ _).mpr (constant c recov x y)⟩

theorem recovery_pullback {f : X → Y} (onto : mapsOnto R S f)
    {Z : Type} {c : Y → Z} (hc : recoverable S c) : recoverable R (fun x => c (f x)) := by
  have hit (x : X) (i : Z) : reaches R (fun z => c (f z) = i) x ↔
      reaches S (fun z => c z = i) (f x) := by
    constructor
    · rintro ⟨y,h,e⟩
      exact ⟨f y,(onto.2 x _).mpr ⟨y,h,rfl⟩,e⟩
    rintro ⟨y,h,e⟩
    obtain ⟨z,hz,rfl⟩ := (onto.2 x y).mp h
    exact ⟨z,hz,e⟩
  intro x y same
  exact hc _ _ (fun i => (hit x i).symm.trans ((same i).trans (hit y i)))

theorem constant_on_image {f : X → Y} (onto : mapsOnto R S f)
    (h : constantColours R m) : constantColours S m := by
  intro c hc x y
  obtain ⟨u,rfl⟩ := onto.1 x
  obtain ⟨v,rfl⟩ := onto.1 y
  exact h _ (recovery_pullback onto hc) u v

theorem positive_must_merge (limit : recoveryLimit) {D : Fin m → Fin m → Prop}
    (pos : positiveImage D) : fullyMerged D := by
  apply (constant_iff_merged D).mp
  apply Classical.byContradiction
  intro bad
  apply pos
  refine fairTypical.mono (P := fun _ R => constantColours R m)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R D f) (limit m) ?_
  rintro n R h ⟨f,hf⟩
  exact bad (constant_on_image hf h)

end RandomKripke
