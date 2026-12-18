import RandomKripke.TestFragment

/-! Three membership patterns reduce to two disjoint predicates. The
joint-hit application has a separate probability premise. -/

namespace RandomKripke
open Formula

variable {n d b : Nat} {R : Fin n → Fin n → Prop}

theorem simultaneous_supplies (hn : 0 < n) {P : Fin d → Fin n → Prop}
    (ok : simultaneous R P) : supplies R P b := by
  classical
  obtain ⟨p,old,test⟩ := ok
  obtain ⟨l,_,cover⟩ := profile_list n
  obtain ⟨k,_,f,inj,mem⟩ := index_list l
  have onto (x) := (mem x).mp (cover x)
  let g (x) := Classical.choose (onto x)
  have inv (x) : f (g x) = x := Classical.choose_spec (onto x)
  have rev (i) : g (f i) = i := inj _ _ (inv _)
  let D := fun i j => profileFrame R (f i) (f j)
  have morph : mapsOnto (profileFrame R) D g := by
    refine ⟨fun i => ⟨f i,rev i⟩,fun x i => ⟨fun he => ⟨f i,?_,rev _⟩,?_⟩⟩
    · unfold D at he
      rwa [inv] at he
    rintro ⟨y,e,rfl⟩
    unfold D
    rwa [inv,inv]
  have pos : positiveImage D := by
    have hk := Nat.zero_lt_of_lt (g (.inl ⟨0,hn⟩)).isLt
    exact (positive_image_iff _ hk).mpr (fun _ h => image_valid morph (profile_valid R h))
  intro m _ c
  refine ⟨k,D,p ∘ f,pos,?_,?_⟩
  · exact fun x => ⟨g (.inl x),by simp only [Function.comp_apply,inv,old]⟩
  intro i y
  apply Iff.trans _ (test i (f y))
  constructor
  · rintro ⟨z,e,h⟩
    exact ⟨f z,e,h⟩
  rintro ⟨z,e,h⟩
  exact ⟨g z,by unfold D; rwa [inv],by simp only [Function.comp_apply,inv]; exact h⟩

/-- If all colours except possibly r are hit everywhere, the profile
construction suffices. Unused colours are allowed, including r itself. -/
theorem partition_one_exception (hn : 0 < n) (step : twoSteps R)
    (free : ¬ missedCycle R 1) (c : Fin n → Fin d) (r : Fin d)
    (other : ∀ i, i ≠ r → ∀ x, reaches R (colourClasses c i) x) :
    simultaneous R (colourClasses c) := by
  classical
  let P := colourClasses c
  let live := fun i => ∃ x, P i x
  have live_hit (i x) (h : reaches R (P i) x) : live i := by
    obtain ⟨y,_,e⟩ := h
    exact ⟨y,e⟩
  have maximal (x) (safe : ∀ i, P i x → ∀ y, reaches R (P i) y)
      (full : ∀ i, live i → reaches R (P i) x)
      (seed : ∀ i, live i → ∃ z, P i z ∧ (live r → reaches R (P r) z)) :
      simultaneous R P := by
    apply assignment_sufficient (L := live)
    constructor
    · intro O
      refine ⟨x,fun i h => ⟨⟨x,h⟩,safe i h⟩,fun i => ⟨fun h => Or.inl (live_hit _ _ h),?_⟩⟩
      rintro (hi | ⟨y,_,hy⟩)
      · exact full i hi
      exact full i ⟨y,hy⟩
    intro i hi
    obtain ⟨z,hz,hit⟩ := seed i hi
    refine ⟨z,hz,fun j hj => ⟨z,hj⟩,?_⟩
    intro j hj
    by_cases e : j = r
    · subst j
      exact hit hj
    exact other j e z
  by_cases common : live r → ∀ x, reaches R (P r) x
  · have every (i) (h : live i) (x) : reaches R (P i) x := by
      by_cases e : i = r
      · subst i
        exact common h x
      exact other i e x
    refine maximal ⟨0,hn⟩ (fun i h => every i ⟨_,h⟩) (fun i h => every i h _) ?_
    rintro i ⟨z,hz⟩
    exact ⟨z,hz,fun hr => common hr z⟩
  have hr : live r := Classical.byContradiction fun e => common (fun h => False.elim (e h))
  obtain ⟨a,miss⟩ := Classical.not_forall.mp (show ¬ ∀ x, reaches R (P r) x from fun h =>
    common (fun _ => h))
  obtain ⟨b',hb⟩ := hr
  obtain ⟨u,e₁,e₂⟩ := step a b'
  have safe : ¬ P r u := fun h => miss ⟨u,e₁,h⟩
  have high : reaches R (P r) u := ⟨b',e₂,hb⟩
  have safe_at (y) (hy : ¬ P r y) (j) (hj : P j y) : j ≠ r := by
    rintro rfl
    exact hy hj
  by_cases low : ∃ y, ¬ P r y ∧ ¬ reaches R (P r) y
  · obtain ⟨v,hv,no⟩ := low
    apply assignment_sufficient (L := fun i => i ≠ r)
    constructor
    · intro O
      by_cases marked : ∃ z, O z ∧ P r z
      · refine ⟨u,fun i h => ⟨safe_at _ safe i h,other i (safe_at _ safe i h)⟩,?_⟩
        intro j
        by_cases hj : j = r
        · subst j
          exact ⟨fun _ => Or.inr marked,fun _ => high⟩
        exact ⟨fun _ => Or.inl hj,fun _ => other j hj u⟩
      refine ⟨v,fun i h => ⟨safe_at _ hv i h,other i (safe_at _ hv i h)⟩,?_⟩
      intro j
      by_cases hj : j = r
      · subst j
        exact ⟨fun h => False.elim (no h),fun h => False.elim (h.elim (fun e => e rfl) marked)⟩
      exact ⟨fun _ => Or.inl hj,fun _ => other j hj v⟩
    intro i ne
    obtain ⟨z,hz⟩ := live_hit i a (other i ne a)
    have out : ¬ P r z := fun h => ne (Eq.trans (Eq.symm hz) h)
    exact ⟨z,hz,safe_at _ out,fun j hj => other j hj z⟩
  have paired : ∃ z, P r z ∧ reaches R (P r) z := by
    apply Classical.byContradiction
    intro no
    apply free
    refine ⟨fun _ => P r,fun _ => ⟨b',hb⟩,fun i j h => False.elim (h (Subsingleton.elim i j)),?_⟩
    intro _ x
    exact ⟨fun h e => no ⟨x,h,e⟩,fun e => Classical.byContradiction fun h => low ⟨x,h,e⟩⟩
  refine maximal u (fun i h => other i (safe_at _ safe i h)) ?_ ?_
  · intro i _
    by_cases h : i = r
    · subst i
      exact high
    exact other i h u
  intro i hi
  by_cases h : i = r
  · subst i
    obtain ⟨z,hz,seen⟩ := paired
    exact ⟨z,hz,fun _ => seen⟩
  obtain ⟨z,hz⟩ := hi
  exact ⟨z,hz,fun _ => Classical.byContradiction fun e =>
    low ⟨z,fun he => h (Eq.trans (Eq.symm hz) he),e⟩⟩

/-- Common-neighbour extension forces one colour to be hit everywhere. -/
theorem partition_common (hn : d ≤ n) (ext : commonNeighbours R d) (c : Fin n → Fin d) :
    ∃ i, ∀ x, reaches R (colourClasses c i) x := by
  classical
  apply Classical.byContradiction
  intro h
  have miss (i) := Classical.not_forall.mp (show ¬ ∀ x, reaches R (colourClasses c i) x
    from fun ok => h ⟨i,ok⟩)
  let f := fun i => Classical.choose (miss i)
  obtain ⟨z,hz⟩ := common_for_markers hn ext ((List.finRange d).map f) (by simp)
  have mem : f (c z) ∈ (List.finRange d).map f := List.mem_map.mpr ⟨c z,List.mem_finRange _,rfl⟩
  exact Classical.choose_spec (miss (c z)) ⟨z,(hz _ mem).1,rfl⟩

def pairEvent (b : Nat) : LabelledEvent :=
  fun n R => ∀ P, exclusiveTests 2 n R P →
    ∀ l, l ≤ b → ∀ c : Fin n → Fin l,
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin 2 → Fin k → Prop)
      (u : Fin k → Fin l), positiveImage D ∧
      (∀ x, ∃ y, colourRow R P c D Q u x y) ∧
      (∀ y, ∃ x, colourRow R P c D Q u x y)

/-- Copy the two classes which are not universally hit. Every centre of
the resulting image is automatically in the omitted class. -/
theorem partition_unique (hn : 0 < n) (ok : pairEvent b n R)
    (c : Fin n → Fin 3) (a : Fin 3) (every : ∀ x, reaches R (colourClasses c a) x)
    (unique : ∀ i, (∀ x, reaches R (colourClasses c i) x) → i = a) :
    supplies R (colourClasses c) b := by
  classical
  have pick : ∃ g : Fin 2 → Fin 3, (∀ i j, g i = g j → i = j) ∧
      (∀ i, g i ≠ a) ∧ ∀ j, j ≠ a → ∃ i, g i = j := by
    let g := fun (z : Fin 3) (i : Fin 2) =>
      if z = 0 then (if i = 0 then (1 : Fin 3) else 2)
      else if i = 0 then 0 else if z = 1 then 2 else 1
    have hg : ∀ z, (∀ i j, g z i = g z j → i = j) ∧ (∀ i, g z i ≠ z) ∧
        ∀ j, j ≠ z → ∃ i, g z i = j := by unfold g; decide
    exact ⟨g a,hg a⟩
  obtain ⟨g,inj,out,cover⟩ := pick
  let P := fun i => colourClasses c (g i)
  have ex : exclusiveTests 2 n R P :=
    ⟨hn,fun x i j hi hj => inj _ _ (Eq.trans (Eq.symm hi) hj)⟩
  intro l hl v
  obtain ⟨k,D,Q,u,pos,left,right⟩ := ok P ex l hl v
  let f := fun y => Classical.choose (right y)
  have eq (y) : colourRow R P v D Q u (f y) y := Classical.choose_spec (right y)
  have cent : hasCentre D := Classical.byContradiction fun h => pos (fair_noncentral_zero D h)
  obtain ⟨w,hw⟩ := cent
  have blank : c (f w) = a := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi⟩ := cover _ h
    have mem : Q i w := ((eq w).2 i).1.mp hi.symm
    apply out i
    apply unique
    intro x
    obtain ⟨y,e⟩ := left x
    exact (e.2 i).2.mpr ⟨w,(hw y).1,mem⟩
  refine ⟨k,D,f,pos,?_,?_⟩
  · intro x
    obtain ⟨y,e⟩ := left x
    exact ⟨y,(eq y).1.trans e.1.symm⟩
  intro j y
  by_cases h : j = a
  · subst j
    exact ⟨fun _ => every _,fun _ => ⟨w,(hw y).1,blank⟩⟩
  obtain ⟨i,rfl⟩ := cover _ h
  have he : (fun z => colourClasses c (g i) (f z)) = Q i :=
    funext fun z => propext ((eq z).2 i).1
  rw [he]
  exact ((eq y).2 i).2.symm

theorem three_supplies (hn : 3 ≤ n) (ext : commonNeighbours R 3)
    (step : twoSteps R) (free : ¬ missedCycle R 1)
    (ok : pairEvent b n R) (c : Fin n → Fin 3) :
    supplies R (colourClasses c) b := by
  obtain ⟨a,ha⟩ := partition_common hn ext c
  by_cases second : ∃ j, j ≠ a ∧ ∀ x, reaches R (colourClasses c j) x
  · obtain ⟨j,ne,hj⟩ := second
    have other : ∃ r : Fin 3, r ≠ j ∧ r ≠ a := by
      by_cases h : (0 : Fin 3) ≠ j ∧ 0 ≠ a
      · exact ⟨0,h⟩
      by_cases e : (1 : Fin 3) ≠ j ∧ 1 ≠ a
      · exact ⟨1,e⟩
      exact ⟨2,by omega,by omega⟩
    obtain ⟨r,h₁,h₂⟩ := other
    apply simultaneous_supplies (by omega)
    apply partition_one_exception (by omega) step free c r
    intro i hi
    have : i = j ∨ i = a := by omega
    rcases this with rfl | rfl
    · exact hj
    exact ha
  apply partition_unique (by omega) ok c a ha
  exact fun i hi => Classical.byContradiction fun h => second ⟨i,h,hi⟩

/-- A demand bound may absorb both the auxiliary colour and all row bits. -/
theorem capacity_to_colours {G : Restriction d} (h : capacityPrinciple G) :
    colouredPrinciple G := by
  classical
  intro b
  let L := List.range (2*d+b)
  let B := (bitChoices L).length
  refine fairTypical.mono (P := fun n R => ∀ P, G n R P → supplies R P B)
    (Q := fun n R => ∀ P, G n R P → ∀ l, l ≤ b → ∀ c : Fin n → Fin l,
      ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin d → Fin k → Prop)
        (u : Fin k → Fin l), positiveImage D ∧
        (∀ x, ∃ y, colourRow R P c D Q u x y) ∧
        (∀ y, ∃ x, colourRow R P c D Q u x y)) (h B) ?_
  intro n S ok P hp l le c
  let V := fun (j : Nat) (x : Fin n) =>
    if h : j < d then P ⟨j,h⟩ x
    else if e : j-d < d then reaches S (P ⟨j-d,e⟩) x else j = 2*d + (c x).val
  obtain ⟨v,hv⟩ := code_memberships L V
  obtain ⟨k,D,f,pos,cov,hit⟩ := ok P hp B (Nat.le_refl _) v
  let Q := fun i z => P i (f z)
  have agree (x z) (e : v (f z) = v x) : colourRow S P c D Q (c ∘ f) x z := by
    have same := (hv _ _).mp e
    constructor
    · have hc := same (2*d+(c x).val) (List.mem_range.mpr (by omega))
      have ht (y) : V (2*d+(c x).val) y ↔ (c x).val = (c y).val := by
        simp [V,show ¬ 2*d+(c x).val < d by omega,show ¬ 2*d+(c x).val-d < d by omega]
      exact Fin.ext ((ht _).mp (hc.mpr ((ht _).mpr rfl)))
    intro i
    have m := same i.val (List.mem_range.mpr (by omega))
    have a := same (d+i.val) (List.mem_range.mpr (by omega))
    have hm (y) : V i.val y = P i y := by simp [V,i.isLt]
    have ha (y) : V (d+i.val) y = reaches S (P i) y := by
      simp [V,show ¬ d+i.val < d by omega,i.isLt]
    rw [hm,hm] at m
    rw [ha,ha] at a
    exact ⟨m.symm,a.symm.trans (hit i z).symm⟩
  refine ⟨k,D,Q,c ∘ f,pos,?_,fun y => ⟨f y,agree _ _ rfl⟩⟩
  intro x
  obtain ⟨y,e⟩ := cov x
  exact ⟨y,agree x y e⟩

def atMostThreePatterns (d : Nat) : Restriction d :=
  fun n _ P => 0 < n ∧ ∃ c : Fin n → Fin 3,
    ∀ x y, c x = c y → ∀ i, P i x ↔ P i y

theorem three_pattern_capacity (pair : colouredPrinciple (exclusiveTests 2)) (d : Nat) :
    capacityPrinciple (atMostThreePatterns d) := by
  intro b
  have good : fairLimit (fun n R => (3 ≤ n ∧ commonNeighbours R 3) ∧
      (twoSteps R ∧ ¬ missedCycle R 1) ∧ pairEvent b n R) := by
    have ex : fairLimit (fun n R => 3 ≤ n ∧ commonNeighbours R 3) := by
      intro k hk
      obtain ⟨N,hN⟩ := fair_common_neighbours 3 k hk
      refine ⟨max N 3,?_⟩
      intro n hn
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k ?_) (hN n (by omega))
      exact bad_count_mono (fun _ h => ⟨by omega,h⟩) _
    exact fairTypical.meet (P := fun n R => 3 ≤ n ∧ commonNeighbours R 3)
      (Q := fun n R => (twoSteps R ∧ ¬ missedCycle R 1) ∧ pairEvent b n R) ex
      (fairTypical.meet (P := fun _ R => twoSteps R ∧ ¬ missedCycle R 1)
        (Q := pairEvent b) (fairTypical.meet (P := fun _ R => twoSteps R)
          (Q := fun _ R => ¬ missedCycle R 1) fair_two_steps
          (fair_missed_cycle 1 (by decide))) (pair b))
  refine fairTypical.mono (Q := fun n R => ∀ P, atMostThreePatterns d n R P →
    supplies R P b) good ?_
  rintro n S ⟨⟨hn,ex⟩,⟨step,free⟩,ok⟩ P ⟨_,c,hc⟩ l le u
  obtain ⟨k,D,f,pos,cov,copy⟩ := three_supplies hn ex step free ok c l le u
  exact ⟨k,D,f,pos,cov,fun i y =>
    (palette_union_hits copy (P := P i) (fun x z e => hc x z e i) y).symm⟩

theorem three_patterns_iff_pair :
    (∀ d, capacityPrinciple (atMostThreePatterns d)) ↔
    colouredPrinciple (exclusiveTests 2) := by
  refine ⟨?_,three_pattern_capacity⟩
  intro h
  apply capacity_to_colours
  apply capacity_weaken (h 2)
  rintro n S P ⟨hn,ex⟩
  classical
  let c := fun x => if P 0 x then (0 : Fin 3) else if P 1 x then 1 else 2
  have z (x) : P 0 x ↔ c x = 0 := by
    by_cases p : P 0 x
    · simp [c,p]
    by_cases q : P 1 x <;> simp [c,p,q]
  have o (x) : P 1 x ↔ c x = 1 := by
    by_cases p : P 0 x
    · have no : ¬ P 1 x := fun e => (by decide : (0 : Fin 2) ≠ 1) (ex _ _ _ p e)
      simp [c,p,no]
    by_cases q : P 1 x <;> simp [c,p,q]
  refine ⟨hn,c,?_⟩
  intro x y e i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [z,z,e]
  rw [o,o,e]

/-- At every point, all nonempty tests are hit together or all missed. -/
def jointTests (d : Nat) : Restriction d :=
  fun n R P => 0 < n ∧ ∀ x i j, reaches R (P i) x → (∃ y, P j y) → reaches R (P j) x

def jointClause (T : Fin d → Formula) (i j : Fin d) :=
  neg (conj (dia (T i)) (conj (neg (globalBox (neg (T j)))) (neg (dia (T j)))))

def jointCondition (T : Fin d → Formula) :=
  globalBox (allIndices fun i => allIndices (jointClause T i))

def jointGuard (T : Fin d → Formula) (a : Formula) :=
  neg (conj (jointCondition T) (neg a))

theorem joint_condition_iff {X : Type} (S : X → X → Prop) (V : Nat → X → Prop)
    (x : X) (T : Fin d → Formula) :
    holds S V (jointCondition T) x ↔ ∀ z i j, reaches S (holds S V (T i)) z →
      (∃ y, holds S V (T j) y) → reaches S (holds S V (T j)) z := by
  unfold jointCondition
  simp only [holds,all_indices_iff]
  constructor
  · rintro h z i j hit ⟨y,hy⟩
    exact Classical.byContradiction fun no => h z i j ⟨hit,fun e => e y hy,no⟩
  intro h z i j fail
  have some : ∃ y, holds S V (T j) y :=
    Classical.byContradiction fun no => fail.2.1 (fun y hy => no ⟨y,hy⟩)
  exact fail.2.2 (h z i j fail.1 some)

theorem capacity_on_failures {G : Restriction d} (rich : capacityPrinciple G)
    {T : Fin d → Formula} {a : Formula} (test : testsIn T a)
    (restricted : ∀ (m : Nat) (S : Fin m → Fin m → Prop) V x, ¬ holds S V a x →
      G m S (fun i => holds S V (T i))) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S a ∧ positiveImage S := by
  apply capacity_fmp rich test
  intro limit
  apply bad
  refine fairTypical.mono (P := fun n S => ∀ V, G n S (fun i => holds S V (T i)) →
    ∀ x, holds S V a x) (Q := fun _ S => valid S a) limit ?_
  intro m S ok V x
  exact Classical.byContradiction fun no => no (ok V (restricted m S V x no) x)

theorem joint_guard_fmp (rich : colouredPrinciple (jointTests d))
    {T : Fin d → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (jointGuard T a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (jointGuard T a) ∧ positiveImage S := by
  refine capacity_on_failures (coloured_capacity rich) (T := T) ?_ ?_ bad
  · refine ⟨?_,test⟩
    change testsIn T (allIndices fun i => allIndices (jointClause T i))
    apply tests_all_indices
    intro i
    apply tests_all_indices
    intro j
    exact ⟨⟨⟨i,rfl⟩,closed i⟩,closed j,⟨j,rfl⟩,closed j⟩
  intro m S V x no
  have fails := Classical.byContradiction no
  exact ⟨Nat.zero_lt_of_lt x.isLt,(joint_condition_iff S V x T).mp fails.1⟩

end RandomKripke
