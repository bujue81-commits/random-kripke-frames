import RandomKripke.OneTestFMP

/-! Exactly when the profile construction can copy old valuations for
many local diamond tests at once, keeping all original points fixed. -/

namespace RandomKripke
open Formula

variable {m d : Nat} {S : Fin m → Fin m → Prop}

def simultaneous (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop) :=
  ∃ p : ProfilePoint m → Fin m, (∀ i, p (.inl i) = i) ∧ ∀ j, respectsTest S (P j) p

/-- L records which tests are populated on the complete new part.
At a cell whose incoming mask is full we need a label safe for every
old row. A hidden cell can populate each additional required test. -/
def compatible (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop)
    (L : Fin d → Prop) :=
  (∀ O : Fin m → Prop, ∃ y,
    (∀ j, P j y → L j ∧ ∀ i, reaches S (P j) i) ∧
    (∀ j, reaches S (P j) y ↔ L j ∨ ∃ i, O i ∧ P j i)) ∧
  (∀ j, L j → ∃ y, P j y ∧ (∀ k, P k y → L k) ∧ (∀ k, L k → reaches S (P k) y))

def newPart (P : Fin d → Fin m → Prop) (p : ProfilePoint m → Fin m) (j : Fin d) :=
  ∃ q, P j (p (.inr q))

theorem cell_reaches (P : Fin d → Fin m → Prop) (p : ProfilePoint m → Fin m)
    (old : ∀ i, p (.inl i) = i) (j : Fin d) (q : Boundary m) :
    reaches (profileFrame S) (fun y => P j (p y)) (.inr q) ↔
      newPart P p j ∨ ∃ i, q.2 i ∧ P j i := by
  constructor
  · rintro ⟨i,e,h⟩
    cases i with
    | inl i => exact Or.inr ⟨i,e,by rwa [old] at h⟩
    | inr r => exact Or.inl ⟨r,h⟩
  · rintro (⟨r,h⟩ | ⟨i,e,h⟩)
    · exact ⟨.inr r,True.intro,h⟩
    exact ⟨.inl i,e,by simpa only [old] using h⟩

theorem assignment_necessary {P : Fin d → Fin m → Prop} (p : ProfilePoint m → Fin m)
    (old : ∀ i, p (.inl i) = i) (test : ∀ j, respectsTest S (P j) p) :
    compatible S P (newPart P p) := by
  constructor
  · intro O
    let q : Boundary m := (fun _ => True,O)
    refine ⟨p (.inr q),?_,fun j =>
      (test j _).symm.trans (cell_reaches P p old j q)⟩
    intro j h
    refine ⟨⟨q,h⟩,fun i => ?_⟩
    have hit := (test j (.inl i)).mp ⟨.inr q,True.intro,h⟩
    rwa [old] at hit
  · rintro j ⟨q,h⟩
    refine ⟨p (.inr q),h,fun k hk => ⟨q,hk⟩,?_⟩
    rintro k ⟨r,hr⟩
    exact (test k _).mp ⟨.inr r,True.intro,hr⟩

/-- A label y can occur on the new part only when its memberships are
contained in L and its hits contain L. -/
def seedLabel (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop)
    (L : Fin d → Prop) (y : Fin m) :=
  (∀ k, P k y → L k) ∧ (∀ k, L k → reaches S (P k) y)

/-- Give each eligible y a different hidden cell. Retain just its
successors lying outside L, and use y itself as the distinguishing bit. -/
def seedCell (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop)
    (L : Fin d → Prop) (y : Fin m) : Boundary m :=
  (fun _ => False,fun i => i = y ∨ (S y i ∧ ∃ j, P j i ∧ ¬ L j))

theorem seed_inj {P : Fin d → Fin m → Prop} {L : Fin d → Prop} {x y : Fin m}
    (hx : seedLabel S P L x) (eq : seedCell S P L x = seedCell S P L y) : x = y := by
  have h : (seedCell S P L x).2 x := Or.inl rfl
  rw [eq] at h
  rcases h with e | ⟨_,j,hj,no⟩
  · exact e
  exact False.elim (no (hx.1 j hj))

theorem seed_hits {P : Fin d → Fin m → Prop} {L : Fin d → Prop} {y : Fin m}
    (hy : seedLabel S P L y) (j : Fin d) :
    reaches S (P j) y ↔ L j ∨ ∃ i, (seedCell S P L y).2 i ∧ P j i := by
  constructor
  · rintro ⟨i,e,h⟩
    by_cases hj : L j
    · exact Or.inl hj
    exact Or.inr ⟨i,Or.inr ⟨e,j,h,hj⟩,h⟩
  rintro (hl | ⟨i,rfl | ⟨e,_⟩,hi⟩)
  · exact hy.2 j hl
  · exact hy.2 j (hy.1 j hi)
  exact ⟨i,e,hi⟩

theorem assignment_sufficient {P : Fin d → Fin m → Prop} {L : Fin d → Prop}
    (ok : compatible S P L) : simultaneous S P := by
  classical
  let seeded := fun q => ∃ y, seedLabel S P L y ∧ seedCell S P L y = q
  let g := fun q : Boundary m => if h : seeded q then Classical.choose h
    else Classical.choose (ok.1 q.2)
  have seed (y) (hy : seedLabel S P L y) : g (seedCell S P L y) = y := by
    have h : seeded (seedCell S P L y) := ⟨y,hy,rfl⟩
    simp only [g,dite_eq_left h]
    exact seed_inj (Classical.choose_spec h).1 (Classical.choose_spec h).2
  have spec (q : Boundary m) :
      (∀ j, P j (g q) → L j ∧ ∀ i, q.1 i → reaches S (P j) i) ∧
      (∀ j, reaches S (P j) (g q) ↔ L j ∨ ∃ i, q.2 i ∧ P j i) := by
    by_cases h : seeded q
    · obtain ⟨y,hy,rfl⟩ := h
      rw [seed y hy]
      exact ⟨fun j hj => ⟨hy.1 j hj,fun _ e => False.elim e⟩,seed_hits hy⟩
    simp only [g,dite_eq_right h]
    obtain ⟨safe,hit⟩ := Classical.choose_spec (ok.1 q.2)
    exact ⟨fun j hj => ⟨(safe j hj).1,fun i _ => (safe j hj).2 i⟩,hit⟩
  let p : ProfilePoint m → Fin m := Sum.elim id g
  have old (i) : p (.inl i) = i := rfl
  have new (j) : newPart P p j ↔ L j := by
    constructor
    · rintro ⟨q,hq⟩
      exact ((spec q).1 j hq).1
    intro hj
    obtain ⟨y,hy,sub,hits⟩ := ok.2 j hj
    refine ⟨seedCell S P L y,?_⟩
    change P j (g _)
    rwa [seed y ⟨sub,hits⟩]
  refine ⟨p,old,?_⟩
  intro j x
  cases x with
  | inl i =>
    constructor
    · rintro ⟨x,e,h⟩
      cases x with
      | inl k => exact ⟨k,e,h⟩
      | inr q => exact ((spec q).1 j h).2 i e
    · rintro ⟨k,e,h⟩
      exact ⟨.inl k,e,h⟩
  | inr q =>
    apply (cell_reaches P p old j q).trans
    rw [new]
    exact ((spec q).2 j).symm

theorem simultaneous_iff (P : Fin d → Fin m → Prop) :
    simultaneous S P ↔ ∃ L, compatible S P L := by
  constructor
  · rintro ⟨p,old,h⟩
    exact ⟨_,assignment_necessary p old h⟩
  · rintro ⟨_,h⟩
    exact assignment_sufficient h

theorem compatible_counterframe {T : Fin d → Formula} {a : Formula}
    (test : testsIn T a) (V : Nat → Fin m → Prop) (x : Fin m) (bad : ¬ holds S V a x)
    (L : Fin d → Prop) (ok : compatible S (fun j => holds S V (T j)) L) :
    ∃ k, k ≤ m+4^m ∧ ∃ R : Fin k → Fin k → Prop, validatesTheory R fairFormula ∧
      ¬ valid R a ∧ fairLimit (fun _ G => ∃ f, mapsOnto G R f) := by
  obtain ⟨p,old,all⟩ := assignment_sufficient ok
  apply index_profile_failure (T := S)
  intro h
  have he := (lift_tests V p old all test (.inl x)).mp (h _ _)
  rw [old] at he
  exact bad he


/-- The final labelling of a finite image need only preserve the selected
tests. It need not be a bounded morphism to the original example. -/
theorem relabel_tests {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {T : Fin d → Formula} (V : Nat → Y → Prop)
    (p : X → Y) (onto : ∀ y, ∃ x, p x = y)
    (test : ∀ j x, reaches R (fun z => holds D V (T j) (p z)) x ↔
      reaches D (holds D V (T j)) (p x))
    {a : Formula} (ht : testsIn T a) (x : X) :
    holds R (fun j z => V j (p z)) a x ↔ holds D V a (p x) := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg _ ih => exact not_congr (ih ht x)
  | conj _ _ ih jh => exact and_congr (ih ht.1 x) (jh ht.2 x)
  | globalBox a ih =>
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := onto y
      exact (ih ht z).mp (h _)
    exact fun h y => (ih ht y).mpr (h _)
  | dia a ih =>
    obtain ⟨⟨i,eq⟩,ha⟩ := ht
    have e := test i x
    rw [eq] at e
    exact Iff.trans (exists_congr (fun y => and_congr Iff.rfl (ih ha y))) e

theorem relabel_counterframe {k : Nat} {R : Fin k → Fin k → Prop}
    (pos : positiveImage R) {T : Fin d → Formula} {a : Formula} (ht : testsIn T a)
    (V : Nat → Fin m → Prop) (x : Fin m) (bad : ¬ holds S V a x)
    (p : Fin k → Fin m) (onto : ∀ y, ∃ z, p z = y)
    (test : ∀ j z, reaches R (fun w => holds S V (T j) (p w)) z ↔
      reaches S (holds S V (T j)) (p z)) :
    validatesTheory R fairFormula ∧ ¬ valid R a := by
  obtain ⟨z,rfl⟩ := onto x
  refine ⟨(positive_image_iff R (Nat.zero_lt_of_lt z.isLt)).mp pos,?_⟩
  exact fun h => bad ((relabel_tests V p onto test ht z).mp (h _ _))

def independentTests (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop) :=
  ∀ i j x, P i x → ¬ reaches S (P j) x

def outsidePatterns (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop) :=
  ∀ O : Fin m → Prop, ∃ y, (∀ j, ¬ P j y) ∧
    ∀ j, reaches S (P j) y ↔ ∃ i, O i ∧ P j i

theorem independent_assignment {P : Fin d → Fin m → Prop}
    (ind : independentTests S P) :
    simultaneous S P ↔ outsidePatterns S P := by
  rw [simultaneous_iff]
  constructor
  · rintro ⟨L,safe,seed⟩
    have empty (j) : ¬ L j := by
      intro h
      obtain ⟨y,hy,_,hit⟩ := seed j h
      exact ind j j y hy (hit j h)
    intro O
    obtain ⟨y,mem,hit⟩ := safe O
    exact ⟨y,fun j h => empty j (mem j h).1,fun j =>
      (hit j).trans (or_iff_right (empty j))⟩
  intro full
  refine ⟨fun _ => False,?_,fun _ h => False.elim h⟩
  intro O
  obtain ⟨y,mem,hit⟩ := full O
  exact ⟨y,fun j h => False.elim (mem j h),fun j => (hit j).trans (or_iff_right id).symm⟩



/-- An omitted subset is an actual subset of the tested union. It is
omitted when no outside row realizes its union of membership masks. -/
def omitted (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop)
    (W : Fin m → Prop) :=
  (∀ x, W x → ∃ i, P i x) ∧
  ¬ ∃ y, (∀ j, ¬ P j y) ∧ ∀ j, reaches S (P j) y ↔ ∃ i, W i ∧ P j i

theorem omitted_iff (P : Fin d → Fin m → Prop) :
    outsidePatterns S P ↔ ∀ W, ¬ omitted S P W := by
  constructor
  · exact fun h W e => e.2 (h W)
  intro none O
  let W := fun x => O x ∧ ∃ i, P i x
  have h : ∃ y, (∀ j, ¬ P j y) ∧ ∀ j, reaches S (P j) y ↔ ∃ i, W i ∧ P j i :=
    Classical.byContradiction fun no => none W ⟨fun _ hx => hx.2,no⟩
  obtain ⟨y,hy,hit⟩ := h
  refine ⟨y,hy,fun j => (hit j).trans ?_⟩
  constructor
  · rintro ⟨i,hi,hj⟩
    exact ⟨i,hi.1,hj⟩
  rintro ⟨i,hi,hj⟩
  exact ⟨i,⟨hi,j,hj⟩,hj⟩

def smallOmission (S : Fin m → Fin m → Prop) (P : Fin d → Fin m → Prop)
    (W : Fin m → Prop) :=
  omitted S P W ∧ ∃ f : Fin d → Option (Fin m), ∃ a : Option (Fin m),
    ∀ x, W x → some x = a ∨ ∃ i, f i = some x

/-- Pick at most one point per test, retaining an optional extra point.
This is what makes a polynomial union bound over two omissions possible. -/
theorem shrink_omission {P : Fin d → Fin m → Prop} {W : Fin m → Prop}
    (bad : omitted S P W) (a : Option (Fin m)) :
    ∃ U, smallOmission S P U ∧ (∀ x, U x → W x) ∧ (∀ x, W x → some x = a → U x) := by
  classical
  let f := fun i => if h : ∃ x, W x ∧ P i x then some (Classical.choose h) else none
  let U := fun x => W x ∧ (some x = a ∨ ∃ i, f i = some x)
  refine ⟨U,⟨⟨fun x h => bad.1 x h.1,?_⟩,f,a,fun _ h => h.2⟩,
    fun _ h => h.1,fun _ h e => ⟨h,Or.inl e⟩⟩
  rintro ⟨y,mem,hit⟩
  apply bad.2
  refine ⟨y,mem,fun j => (hit j).trans ?_⟩
  constructor
  · rintro ⟨x,h,hj⟩
    exact ⟨x,h.1,hj⟩
  intro h
  obtain ⟨hw,hj⟩ := Classical.choose_spec h
  exact ⟨_,⟨hw,Or.inr ⟨j,by simp only [f,dite_eq_left h]⟩⟩,hj⟩

theorem two_small_omissions {P : Fin d → Fin m → Prop} {W Z : Fin m → Prop}
    (hw : omitted S P W) (hz : omitted S P Z) (ne : W ≠ Z) :
    ∃ U V, smallOmission S P U ∧ smallOmission S P V ∧ U ≠ V := by
  have sep {A B : Fin m → Prop} (ha : omitted S P A) (hb : omitted S P B)
      (x : Fin m) (h : A x) (no : ¬ B x) :
      ∃ U V, smallOmission S P U ∧ smallOmission S P V ∧ U ≠ V := by
    obtain ⟨U,hu,_,keep⟩ := shrink_omission ha (some x)
    obtain ⟨V,hv,sub,_⟩ := shrink_omission hb none
    exact ⟨U,V,hu,hv,fun eq => no (sub x (eq ▸ keep x h rfl))⟩
  apply Classical.byContradiction
  intro no
  apply ne
  funext x
  exact propext ⟨fun h => Classical.byContradiction fun n => no (sep hw hz x h n),
    fun h => Classical.byContradiction fun n => no (sep hz hw x h n)⟩



theorem omitted_empty_kernel {P : Fin d → Fin m → Prop} (ind : independentTests S P)
    (active : ∃ x j, P j x) (bad : omitted S P (fun _ => False)) :
    missedCycle S 1 := by
  refine ⟨fun _ x => ∃ j, P j x,fun _ => active,?_,?_⟩
  · intro i j ne
    exact False.elim (ne (Subsingleton.elim i j))
  intro _ x
  constructor
  · rintro ⟨i,hi⟩ ⟨y,e,j,hj⟩
    exact ind i j x hi ⟨y,e,hj⟩
  intro miss
  apply Classical.byContradiction
  intro out
  apply bad.2
  refine ⟨x,fun j h => out ⟨j,h⟩,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨y,e,h⟩
    exact False.elim (miss ⟨y,e,j,h⟩)
  rintro ⟨_,e,_⟩
  exact False.elim e

/-- Each point in a unique omitted subset has a private coordinate.
In particular the subset has at most d points. -/
theorem omitted_private {P : Fin d → Fin m → Prop} {W : Fin m → Prop}
    (bad : omitted S P W) (unique : ∀ Z, omitted S P Z → Z = W)
    (x : Fin m) (hx : W x) :
    ∃ i, P i x ∧ ∀ y, W y → P i y → y = x := by
  classical
  let Z := fun y => W y ∧ y ≠ x
  have same : ¬ omitted S P Z := by
    intro h
    have hz : Z x := (unique Z h).symm ▸ hx
    exact hz.2 rfl
  have exist : ∃ y, (∀ j, ¬ P j y) ∧ ∀ j, reaches S (P j) y ↔ ∃ i, Z i ∧ P j i :=
    Classical.byContradiction fun no => same ⟨fun _ h => bad.1 _ h.1,no⟩
  obtain ⟨y,hy,hit⟩ := exist
  apply Classical.byContradiction
  intro no
  apply bad.2
  refine ⟨y,hy,fun j => (hit j).trans ?_⟩
  constructor
  · rintro ⟨z,h,hj⟩
    exact ⟨z,h.1,hj⟩
  rintro ⟨z,h,hj⟩
  by_cases eq : z = x
  · subst z
    apply Classical.byContradiction
    intro miss
    exact no ⟨j,hj,fun u hu hju =>
      Classical.byContradiction fun ne => miss ⟨u,⟨hu,ne⟩,hju⟩⟩
  exact ⟨z,⟨h,eq⟩,hj⟩



/-- Two local operands suffice. Here the forbidden row goes TO the mark.
The quantification over q also requires an unmarked point. -/
def twoTestExample :=
  let p := atom 0
  let q := atom 1
  let emptyRow := conj (neg (dia p)) (neg (dia q))
  neg (conj (conj p (neg q))
    (conj (neg (globalBox (neg q)))
    (conj (globalBox (neg (conj p (neg emptyRow))))
    (conj (globalBox (neg (conj q (neg emptyRow))))
          (globalBox (neg (conj (dia p) (neg (dia q)))))))))

theorem two_test_syntax : testsIn (fun i : Fin 2 => atom i.val) twoTestExample := by
  have h (i : Fin 2) : ∃ j : Fin 2, atom j.val = atom i.val := ⟨i,rfl⟩
  have h0 : ∃ j : Fin 2, atom j.val = atom 0 := h 0
  have h1 : ∃ j : Fin 2, atom j.val = atom 1 := h 1
  simp only [twoTestExample,testsIn,h0,h1,and_self]

def incomingWitness {X : Type} (R : X → X → Prop) :=
  ∃ (x : X) (B : X → Prop), ¬ B x ∧ (∃ y, B y) ∧
    (∀ i j, (i = x ∨ B i) → (j = x ∨ B j) → ¬ R i j) ∧
    ∀ y, R y x → ∃ z, R y z ∧ B z

theorem two_test_iff {X : Type} (R : X → X → Prop) :
    ¬ valid R twoTestExample ↔ incomingWitness R := by
  classical
  constructor
  · intro bad
    obtain ⟨V,h⟩ := Classical.not_forall.mp bad
    obtain ⟨x,e⟩ := Classical.not_forall.mp h
    replace e := Classical.byContradiction e
    simp only [holds] at e
    obtain ⟨⟨px,nq⟩,ne,pi,qi,arr⟩ := e
    refine ⟨x,V 1,nq,Classical.byContradiction (fun no => ne (fun i hi => no ⟨i,hi⟩)),?_,?_⟩
    · intro i j hi hj edge
      have miss : (¬ ∃ y, R i y ∧ V 0 y) ∧ (¬ ∃ y, R i y ∧ V 1 y) := by
        apply Classical.byContradiction
        intro no
        rcases hi with rfl | hq
        · exact pi _ ⟨px,no⟩
        exact qi _ ⟨hq,no⟩
      rcases hj with rfl | hq
      · exact miss.1 ⟨_,edge,px⟩
      exact miss.2 ⟨_,edge,hq⟩
    intro y hy
    exact Classical.byContradiction (fun no => arr y ⟨⟨x,hy,px⟩,no⟩)
  rintro ⟨x,B,nx,ne,ind,arr⟩ sat
  let V := fun (i : Nat) y => if i = 0 then y = x else B y
  have h := sat V x
  simp only [twoTestExample,holds,V,ite_true,Nat.one_ne_zero,ite_false] at h
  have miss (i) (hi : i = x ∨ B i) :
      (¬ ∃ y, R i y ∧ y = x) ∧ (¬ ∃ y, R i y ∧ B y) := by
    constructor
    · rintro ⟨y,e,hx⟩
      exact ind i y hi (Or.inl hx) e
    rintro ⟨y,e,hb⟩
    exact ind i y hi (Or.inr hb) e
  apply h
  refine ⟨⟨True.intro,nx⟩,fun no => ne.elim (fun i hi => no i hi),fun i e => e.2 (miss i (Or.inl e.1)),
    fun i e => e.2 (miss i (Or.inr e.1)),?_⟩
  rintro i ⟨⟨_,edge,rfl⟩,no⟩
  exact no (arr i edge)


end RandomKripke
