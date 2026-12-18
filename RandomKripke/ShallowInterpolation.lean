import RandomKripke.CraigDepth

/-! Interpolation up to depth two when either side has depth at most one.
Types record a root colour and the set of successor colours on the shared
alphabet. A centred extension duplicates successors when needed. -/

namespace RandomKripke
open Formula

structure CentrePoint where
  n : Nat
  rel : Fin n → Fin n → Prop
  centre : hasCentre rel
  val : Nat → Fin n → Prop
  root : Fin n

def atPoint (M : CentrePoint) (a : Formula) := holds M.rel M.val a M.root

theorem shallow_point_iff {a : Formula} (h : shallow 2 a) :
    fairFormula a ↔ ∀ M : CentrePoint, atPoint M a := by
  refine ⟨fun ok M => shallow_centre_valid M.centre h ok _ _,?_⟩
  intro all
  apply fair_base_validity bit_frame_extensions
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,_,S,c,fail⟩ := finite_centre_of_base_failure bit_frame_extensions bad
  exact fail (fun V x => all ⟨k,S,c,V,x⟩)

def atomList : Formula → List Nat
  | atom i => [i]
  | neg a | dia a | globalBox a => atomList a
  | conj a b => atomList a ++ atomList b

theorem atom_list_iff (i : Nat) (a : Formula) : i ∈ atomList a ↔ atom i ∈ parts a := by
  induction a <;> simp_all [atomList,parts]

theorem in_own_alphabet (a : Formula) : lettersIn (fun i => atom i ∈ parts a) a := by
  suffices ∀ S, (∀ j ∈ atomList a, S j) → lettersIn S a from
    this _ (fun j => (atom_list_iff j a).mp)
  induction a with
  | atom i => exact fun _ h => h i (by simp [atomList])
  | neg a ih | dia a ih | globalBox a ih => exact fun _ h => ih _ h
  | conj a b ih jh =>
    intro S h
    exact ⟨ih S (fun j hj => h j (List.mem_append_left _ hj)),
      jh S (fun j hj => h j (List.mem_append_right _ hj))⟩

variable {X Y : Type} {S : Nat → Prop} {R : X → X → Prop} {T : Y → Y → Prop}
variable {V : Nat → X → Prop} {W : Nat → Y → Prop}

def sameAtoms (S : Nat → Prop) (V : Nat → X → Prop) (W : Nat → Y → Prop)
    (x : X) (y : Y) := ∀ j, S j → (V j x ↔ W j y)

def sameOne (S : Nat → Prop) (R : X → X → Prop) (T : Y → Y → Prop)
    (V : Nat → X → Prop) (W : Nat → Y → Prop) (x : X) (y : Y) :=
  sameAtoms S V W x y ∧
  (∀ u, R x u → ∃ v, T y v ∧ sameAtoms S V W u v) ∧
  (∀ v, T y v → ∃ u, R x u ∧ sameAtoms S V W u v)

theorem same_zero_truth {a : Formula} (plain : inFragment false a)
    (depth : localDepth a ≤ 0) (only : lettersIn S a)
    {x : X} {y : Y} (same : sameAtoms S V W x y) : holds R V a x ↔ holds T W a y := by
  induction a with
  | atom j => exact same j only
  | neg a ih => exact not_congr (ih plain depth only)
  | conj a b ih jh =>
    rw [localDepth] at depth
    exact and_congr (ih plain.1 (by omega) only.1) (jh plain.2 (by omega) only.2)
  | dia a => rw [localDepth] at depth; omega
  | globalBox => exact False.elim (Bool.false_ne_true plain.1)

theorem same_one_truth {a : Formula} (plain : inFragment false a)
    (depth : localDepth a ≤ 1) (only : lettersIn S a)
    {x : X} {y : Y} (same : sameOne S R T V W x y) : holds R V a x ↔ holds T W a y := by
  induction a with
  | atom j => exact same.1 j only
  | neg a ih => exact not_congr (ih plain depth only)
  | conj a b ih jh =>
    rw [localDepth] at depth
    exact and_congr (ih plain.1 (by omega) only.1) (jh plain.2 (by omega) only.2)
  | dia a =>
    rw [localDepth] at depth
    have low : localDepth a ≤ 0 := by omega
    constructor
    · rintro ⟨u,e,h⟩
      obtain ⟨v,f,ok⟩ := same.2.1 u e
      exact ⟨v,f,(same_zero_truth (a := a) (R := R) (T := T) plain low only ok).mp h⟩
    · rintro ⟨v,e,h⟩
      obtain ⟨u,f,ok⟩ := same.2.2 v e
      exact ⟨u,f,(same_zero_truth (a := a) (R := R) (T := T) plain low only ok).mpr h⟩
  | globalBox => exact False.elim (Bool.false_ne_true plain.1)

/-- Keep the full truth of b by a projection. Only the selected root
restricts its successors to matching copies of the second frame. -/
theorem centred_merge {a b : Formula} (plain : inFragment false a)
    (depth : localDepth a ≤ 1) (other : shallow 2 b)
    (apart : fairFormula (neg (conj a b))) (ct : hasCentre T)
    {x : X} {y : Y} (yes : holds R V a x) (also : holds T W b y)
    (match1 : sameOne (sharedLetter a b) R T V W x y) : False := by
  classical
  obtain ⟨d,hd⟩ := ct
  obtain ⟨c,hc,agree⟩ := match1.2.2 d (hd y).1
  let root : Option X × Y := (none,y)
  let D := fun z w : Option X × Y => T z.2 w.2 ∧
    (z = root → ∃ u, w.1 = some u ∧ R x u ∧ sameAtoms (sharedLetter a b) V W u w.2)
  have cen : hasCentre D := by
    refine ⟨(some c,d),fun z => ⟨⟨(hd _).1,fun _ => ⟨c,rfl,hc,agree⟩⟩,
      (hd _).2,?_⟩⟩
    intro e
    have bad : some c = none := congrArg Prod.fst e
    cases bad
  have proj : mapsOnto D T Prod.snd := by
    refine ⟨fun v => ⟨(some x,v),rfl⟩,?_⟩
    intro z v
    constructor
    · intro edge
      by_cases e : z = root
      · subst z
        obtain ⟨u,hu,matchu⟩ := match1.2.2 v edge
        exact ⟨(some u,v),⟨edge,fun _ => ⟨u,rfl,hu,matchu⟩⟩,rfl⟩
      exact ⟨(some x,v),⟨edge,fun eq => False.elim (e eq)⟩,rfl⟩
    · rintro ⟨w,h,rfl⟩
      exact h.1
  let U := fun i (z : Option X × Y) =>
    if atom i ∈ parts b then W i z.2 else V i (z.1.getD x)
  have lift (u : X) (w : Option X × Y) (e : w.1.getD x = u)
      (h : sameAtoms (sharedLetter a b) V W u w.2) :
      sameAtoms (fun i => atom i ∈ parts a) V U u w := by
    intro j hja
    by_cases hjb : atom j ∈ parts b
    · simpa [U,hjb] using h j ⟨hja,hjb⟩
    simp [U,hjb,e]
  have link : sameOne (fun i => atom i ∈ parts a) R D V U x root := by
    refine ⟨lift x root rfl match1.1,?_,?_⟩
    · intro u edge
      obtain ⟨v,f,ok⟩ := match1.2.1 u edge
      exact ⟨(some u,v),⟨f,fun _ => ⟨u,rfl,edge,ok⟩⟩,lift u _ rfl ok⟩
    intro w edge
    obtain ⟨u,e,hu,ok⟩ := edge.2 rfl
    exact ⟨u,hu,lift u w (by rw [e]; rfl) ok⟩
  have first := (same_one_truth plain depth (in_own_alphabet a) link).mp yes
  have eq : holds D U b root ↔ holds T W b y := by
    refine Iff.trans (agree_on_letters ?_ (in_own_alphabet b) _) (pullback proj W b root)
    intro j hj z
    simp [U,hj]
  exact shallow_centre_valid (a := neg (conj a b)) cen ⟨shallow_basic plain 2 (by omega),other⟩ apart U root
    ⟨first,eq.mpr also⟩

def smallTest (S : Nat → Prop) (d : Nat) (f : Formula) :=
  lettersIn S f ∧ inFragment false f ∧ localDepth f ≤ d

def colourTests (p : Nat) : List Nat → List Formula
  | [] => [neg (conj (atom p) (neg (atom p)))]
  | i :: l =>
    let rest := colourTests p l
    rest.map (conj (atom i)) ++ rest.map (conj (neg (atom i)))

theorem colour_tests_small {p : Nat} (hp : S p) (l : List Nat)
    (ok : ∀ j ∈ l, S j) (f : Formula) (mem : f ∈ colourTests p l) :
    smallTest S 0 f := by
  induction l generalizing f with
  | nil =>
    simp [colourTests] at mem
    subst f
    exact ⟨⟨hp,hp⟩,⟨trivial,trivial⟩,Nat.le_refl 0⟩
  | cons i l ih =>
    have h := ok i (by simp)
    have tail := fun j hj => ok j (List.mem_cons_of_mem i hj)
    rw [colourTests] at mem
    rcases List.mem_append.mp mem with m|m <;>
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m <;>
      obtain ⟨hg,bg,dg⟩ := ih tail g mg <;>
      exact ⟨⟨h,hg⟩,⟨trivial,bg⟩,by simp [localDepth,dg]⟩

theorem colour_description (p : Nat) (l : List Nat) (V : Nat → X → Prop) (x : X) :
    ∃ f ∈ colourTests p l, ∀ (M : CentrePoint) (z : Fin M.n),
      holds M.rel M.val f z ↔ ∀ j ∈ l, V j x ↔ M.val j z := by
  induction l with
  | nil =>
    exact ⟨neg (conj (atom p) (neg (atom p))),by simp [colourTests],
      fun M z => by simp [holds]⟩
  | cons i l ih =>
    obtain ⟨g,mg,desc⟩ := ih
    by_cases h : V i x
    · refine ⟨conj (atom i) g,?_,?_⟩
      · rw [colourTests]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨g,mg,rfl⟩)
      intro M z
      simp [holds,desc,h]
    · refine ⟨conj (neg (atom i)) g,?_,?_⟩
      · rw [colourTests]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨g,mg,rfl⟩)
      intro M z
      simp [holds,desc,h]

def oneTests (p : Nat) (l : List Nat) :=
  l.map atom ++ (colourTests p l).map dia

theorem one_tests_small {p : Nat} (hp : S p) {l : List Nat} (ok : ∀ j ∈ l, S j)
    (f : Formula) (mem : f ∈ oneTests p l) : smallTest S 1 f := by
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact ⟨ok i hi,trivial,by simp [localDepth]⟩
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b,c⟩ := colour_tests_small hp l ok g mg
  exact ⟨a,b,by rw [localDepth]; omega⟩

theorem one_tests_match {p : Nat} {l : List Nat} (ok : ∀ j, j ∈ l ↔ S j)
    {M N : CentrePoint} (h : ∀ f ∈ oneTests p l, atPoint M f ↔ atPoint N f) :
    sameOne S M.rel N.rel M.val N.val M.root N.root := by
  have colours (f) (mem : f ∈ colourTests p l) :=
    h (dia f) (List.mem_append_right _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
  constructor
  · intro i hi
    exact h (atom i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,(ok i).mpr hi,rfl⟩))
  constructor
  · intro x hx
    obtain ⟨g,mg,desc⟩ := colour_description p l M.val x
    obtain ⟨y,hy,gy⟩ := (colours g mg).mp ⟨x,hx,(desc M x).mpr (fun _ _ => Iff.rfl)⟩
    exact ⟨y,hy,fun i hi => (desc N y).mp gy i ((ok i).mpr hi)⟩
  · intro y hy
    obtain ⟨g,mg,desc⟩ := colour_description p l N.val y
    obtain ⟨x,hx,gx⟩ := (colours g mg).mpr ⟨y,hy,(desc N y).mpr (fun _ _ => Iff.rfl)⟩
    exact ⟨x,hx,fun i hi => ((desc M x).mp gx i ((ok i).mpr hi)).symm⟩

theorem separate_by_tests {p d : Nat} (hp : S p) (l : List Formula)
    (good : ∀ f ∈ l, smallTest S d f) (L R : CentrePoint → Prop)
    (sep : ∀ M N, L M → R N → (∀ f ∈ l, atPoint M f ↔ atPoint N f) → False) :
    ∃ i, smallTest S d i ∧ (∀ M, L M → atPoint M i) ∧ (∀ N, R N → ¬ atPoint N i) := by
  induction l generalizing L R with
  | nil =>
    let bot := conj (atom p) (neg (atom p))
    have small : smallTest S d bot := ⟨⟨hp,hp⟩,⟨trivial,trivial⟩,by simp [bot,localDepth]⟩
    by_cases e : ∃ M, L M
    · obtain ⟨M,hM⟩ := e
      exact ⟨neg bot,small,fun _ _ bad => bad.2 bad.1,
        fun N hN _ => sep M N hM hN (by simp)⟩
    exact ⟨bot,small,fun M yes => False.elim (e ⟨M,yes⟩),fun _ _ bad => bad.2 bad.1⟩
  | cons f l ih =>
    have tail := ih (fun g hg => good g (List.mem_cons_of_mem _ hg))
    obtain ⟨i,⟨si,bi,di⟩,li,ri⟩ := tail (fun M => L M ∧ atPoint M f)
      (fun M => R M ∧ atPoint M f) (by
        rintro M N ⟨m,u⟩ ⟨n,v⟩ h
        exact sep M N m n (by simpa only [List.forall_mem_cons] using And.intro (iff_of_true u v) h))
    obtain ⟨j,⟨sj,bj,dj⟩,lj,rj⟩ := tail (fun M => L M ∧ ¬ atPoint M f)
      (fun M => R M ∧ ¬ atPoint M f) (by
        rintro M N ⟨m,u⟩ ⟨n,v⟩ h
        exact sep M N m n (by simpa only [List.forall_mem_cons] using And.intro (iff_of_false u v) h))
    obtain ⟨sf,bf,df⟩ := good f (by simp)
    refine ⟨levelOr (conj f i) (conj (neg f) j),
      ⟨⟨⟨sf,si⟩,⟨sf,sj⟩⟩,⟨⟨bf,bi⟩,⟨bf,bj⟩⟩,?_⟩,?_,?_⟩
    · simp only [levelOr,localDepth]
      omega
    · intro M m
      apply (level_or_iff _ _ _ _ _).mpr
      by_cases e : atPoint M f
      · exact Or.inl ⟨e,li M ⟨m,e⟩⟩
      exact Or.inr ⟨e,lj M ⟨m,e⟩⟩
    intro N n bad
    rcases (level_or_iff _ _ _ _ _).mp bad with h|h
    · exact ri N ⟨n,h.1⟩ h.2
    exact rj N ⟨n,h.1⟩ h.2

theorem one_side_separator {a b : Formula} (plain : inFragment false a)
    (depth : localDepth a ≤ 1) (other : shallow 2 b)
    (common : ∃ p, sharedLetter a b p) (apart : fairFormula (neg (conj a b))) :
    ∃ i, smallTest (sharedLetter a b) 1 i ∧
      (∀ M, atPoint M a → atPoint M i) ∧ (∀ N, atPoint N b → ¬ atPoint N i) := by
  classical
  obtain ⟨p,hp⟩ := common
  let l := (atomList a).filter (fun j => decide (atom j ∈ parts b))
  have ok (j) : j ∈ l ↔ sharedLetter a b j := by simp [l,atom_list_iff,sharedLetter]
  apply separate_by_tests hp (oneTests p l) (one_tests_small hp (fun j => (ok j).mp))
    (fun M => atPoint M a) (fun M => atPoint M b)
  intro M N m n h
  exact centred_merge plain depth other apart N.centre m n (one_tests_match ok h)

/-- Sharp basic depth statement with a nonempty common alphabet.
The interpolant needs at most one local step. -/
theorem small_side_craig {a b : Formula} (ba : inFragment false a) (bb : inFragment false b)
    (da : localDepth a ≤ 2) (db : localDepth b ≤ 2)
    (small : localDepth a ≤ 1 ∨ localDepth b ≤ 1)
    (common : ∃ j, sharedLetter a b j) (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 1 ∧ interpolates a b i := by
  have sa := shallow_basic ba 2 da
  have sb := shallow_basic bb 2 db
  suffices ∃ i, smallTest (sharedLetter a b) 1 i ∧
      (∀ M, atPoint M a → atPoint M i) ∧ (∀ N, ¬ atPoint N b → ¬ atPoint N i) by
    obtain ⟨i,⟨letters,bi,di⟩,left,right⟩ := this
    have si := shallow_basic bi 2 (by omega)
    refine ⟨i,bi,di,letters,(shallow_point_iff (a := craigArrow a i) ⟨sa,si⟩).mpr ?_,
      (shallow_point_iff (a := craigArrow i b) ⟨si,sb⟩).mpr ?_⟩
    · exact fun M => craig_arrow_iff.mpr (left M)
    exact fun M => craig_arrow_iff.mpr fun yes => Classical.byContradiction fun no =>
      right M no yes
  rcases small with lo|lo
  · have eq : sharedLetter a (neg b) = sharedLetter a b := by
      funext j
      simp [sharedLetter,parts]
    have s := one_side_separator (b := neg b) ba lo sb (by rw [eq]; exact common) h
    rw [eq] at s
    exact s
  have eq : sharedLetter (neg b) a = sharedLetter a b := by
    funext j
    simp [sharedLetter,parts,and_comm]
  have flip : fairFormula (neg (conj (neg b) a)) := by
    apply (shallow_point_iff (a := neg (conj (neg b) a)) ⟨sb,sa⟩).mpr
    intro M bad
    exact (shallow_point_iff (a := craigArrow a b) ⟨sa,sb⟩).mp h M ⟨bad.2,bad.1⟩
  have s := one_side_separator (a := neg b) (b := a) bb lo sa
    (by rw [eq]; exact common) flip
  rw [eq] at s
  obtain ⟨i,si,l,r⟩ := s
  exact ⟨neg i,si,r,fun M no ni => ni (l M no)⟩

/-- A propositional side imposes no depth bound on the other side. -/
theorem zero_antecedent_craig {a b : Formula} (ba : inFragment false a)
    (da : localDepth a ≤ 0) (common : ∃ j, sharedLetter a b j)
    (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 0 ∧ interpolates a b i := by
  classical
  obtain ⟨p,hp⟩ := common
  let l := (atomList a).filter (fun j => decide (atom j ∈ parts b))
  have ok (j) : j ∈ l ↔ sharedLetter a b j := by simp [l,atom_list_iff,sharedLetter]
  let bad := fun N : CentrePoint => ¬ ∃ M : CentrePoint, atPoint M a ∧
    sameAtoms (sharedLetter a b) M.val N.val M.root N.root
  have good (f) (hf : f ∈ l.map atom) : smallTest (sharedLetter a b) 0 f := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact ⟨(ok j).mp hj,trivial,Nat.le_refl 0⟩
  obtain ⟨i,⟨si,bi,di⟩,left,right⟩ := separate_by_tests hp (l.map atom) good
    (fun M => atPoint M a) bad (by
      intro M N m n eq
      exact n ⟨M,m,fun j hj => eq (atom j)
        (List.mem_map.mpr ⟨j,(ok j).mpr hj,rfl⟩)⟩)
  refine ⟨i,bi,di,si,?_,?_⟩
  · apply (shallow_point_iff (a := craigArrow a i)
      ⟨shallow_basic ba 2 (by omega),shallow_basic bi 2 (by omega)⟩).mpr
    exact fun M => craig_arrow_iff.mpr (left M)
  apply fairTypical.mono (P := fun _ R => valid R (craigArrow a b))
    (Q := fun _ R => valid R (craigArrow i b)) h
  intro n R validab V x
  apply craig_arrow_iff.mpr
  intro yes
  let N : CentrePoint := ⟨1,fun _ _ => True,⟨0,fun _ => ⟨trivial,trivial⟩⟩,
    (fun j _ => V j x),0⟩
  have t : atPoint N i := (same_zero_truth (R := R) (T := N.rel) (V := V)
    (W := N.val) (x := x) (y := N.root) bi di si (fun _ _ => Iff.rfl)).mp yes
  have poss : ¬ bad N := fun no => right N no t
  obtain ⟨M,m,eq⟩ := Classical.byContradiction poss
  let U := fun j (z : Fin n) => if atom j ∈ parts b then V j z else M.val j M.root
  have same : sameAtoms (fun j => atom j ∈ parts a) M.val U M.root x := by
    intro j ha
    by_cases hb : atom j ∈ parts b
    · exact (eq j ⟨ha,hb⟩).trans (by simp [N,U,hb])
    simp [U,hb]
  have now := (same_zero_truth (R := M.rel) (T := R) ba da (in_own_alphabet a) same).mp m
  have out := craig_arrow_iff.mp (validab U x) now
  exact (agree_on_letters (R := R) (V := U) (W := V) (fun j hj z => by simp [U,hj])
    (in_own_alphabet b) x).mp out

theorem zero_consequent_craig {a b : Formula} (bb : inFragment false b)
    (db : localDepth b ≤ 0) (common : ∃ j, sharedLetter a b j)
    (h : fairFormula (craigArrow a b)) :
    ∃ i, inFragment false i ∧ localDepth i ≤ 0 ∧ interpolates a b i := by
  have eq : sharedLetter (neg b) (neg a) = sharedLetter a b := by
    funext j
    simp [sharedLetter,parts,and_comm]
  have flip : fairFormula (craigArrow (neg b) (neg a)) := by
    apply fairTypical.mono (P := fun _ R => valid R (craigArrow a b))
      (Q := fun _ R => valid R (craigArrow (neg b) (neg a))) h
    exact fun _ _ f V x => craig_arrow_iff.mpr fun nb t => nb (craig_arrow_iff.mp (f V x) t)
  obtain ⟨i,bi,di,letters,left,right⟩ := zero_antecedent_craig
    (a := neg b) (b := neg a) bb db (by rw [eq]; exact common) flip
  rw [eq] at letters
  refine ⟨neg i,bi,di,letters,?_,?_⟩
  · apply fairTypical.mono (P := fun _ R => valid R (craigArrow i (neg a)))
      (Q := fun _ R => valid R (craigArrow a (neg i))) right
    exact fun _ _ f V x => craig_arrow_iff.mpr fun t k => craig_arrow_iff.mp (f V x) k t
  apply fairTypical.mono (P := fun _ R => valid R (craigArrow (neg b) i))
    (Q := fun _ R => valid R (craigArrow (neg i) b)) left
  exact fun _ _ f V x => craig_arrow_iff.mpr fun no =>
    Classical.byContradiction fun nb => no (craig_arrow_iff.mp (f V x) nb)

end RandomKripke
