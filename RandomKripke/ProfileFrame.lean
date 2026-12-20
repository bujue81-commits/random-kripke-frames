import RandomKripke.SignedExtensions

/-! Keep a prescribed finite induced subframe and classify all other
vertices by their two directed incidence vectors to it. The resulting
finite frame occurs as a bounded-morphic image with probability tending
to one, even if the prescribed subframe has no centre. -/

namespace RandomKripke

variable {m n : Nat}

theorem embed_prescribed {R : Fin n → Fin n → Prop} (k : Nat) (ext : extendsUpTo R k)
    (S : Fin m → Fin m → Prop) (le : m ≤ k) :
    ∃ e : Fin m → Fin n, (∀ i j, e i = e j → i = j) ∧
      ∀ i j, R (e i) (e j) ↔ S i j := by
  induction m with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨g,inj,edges⟩ := ih (fun i j => S i.succ j.succ) (by omega)
    let l := (List.finRange m).map g
    have mem (i) : g i ∈ l := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    let lift := fun (p : Fin m → Prop) (x : Fin n) => ∃ i, g i = x ∧ p i
    have eq (p i) : lift p (g i) ↔ p i := by
      constructor
      · rintro ⟨j,h,hj⟩
        exact inj j i h ▸ hj
      exact fun hi => ⟨i,rfl,hi⟩
    obtain ⟨z,hz,hloop,h⟩ := ext l (mapped_nodup _ (List.nodup_finRange m) g inj)
      (by simp [l]; omega) (lift (fun i => S i.succ 0)) (lift (fun i => S 0 i.succ)) (S 0 0)
    let f : Fin (m+1) → Fin n := Fin.cases z g
    refine ⟨f,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · rename_i j
        change z = g j → _
        exact fun he => False.elim (hz (he.symm ▸ mem j))
      · rename_i i
        change g i = z → _
        exact fun he => False.elim (hz (he ▸ mem i))
      · exact fun he => congrArg Fin.succ (inj _ _ he)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact hloop
      · exact (h _ (mem _)).2.trans (eq _ _)
      · exact (h _ (mem _)).1.trans (eq _ _)
      · exact edges _ _

abbrev Boundary (m : Nat) := (Fin m → Prop) × (Fin m → Prop)
abbrev ProfilePoint (m : Nat) := Fin m ⊕ Boundary m

def profileFrame (S : Fin m → Fin m → Prop) : ProfilePoint m → ProfilePoint m → Prop
  | .inl i, .inl j => S i j
  | .inl i, .inr p => p.1 i
  | .inr p, .inl i => p.2 i
  | .inr _, .inr _ => True

def boundaryOf (R : Fin n → Fin n → Prop) (e : Fin m → Fin n) (x : Fin n) : Boundary m :=
  (fun i => R (e i) x, fun i => R x (e i))

/-- The extra parameter x, when external, forces a hit into any chosen cell. -/
theorem cell_hit {R : Fin n → Fin n → Prop} (ext : extendsUpTo R (m+1))
    {e : Fin m → Fin n} (inj : ∀ i j, e i = e j → i = j)
    (p : Boundary m) (x : Fin n) :
    ∃ z, (¬ ∃ i, e i = z) ∧ boundaryOf R e z = p ∧ ((¬ ∃ i, e i = x) → R x z) := by
  classical
  let l := (List.finRange m).map e
  have mem (y) : y ∈ l ↔ ∃ i, e i = y := by simp [l,List.mem_finRange]
  let s := if x ∈ l then l else x::l
  have nd : s.Nodup := by
    have hl : l.Nodup := mapped_nodup _ (List.nodup_finRange m) e inj
    unfold s
    split <;> simp_all only [List.nodup_cons,not_false_eq_true,true_and]
  have len : s.length ≤ m+1 := by unfold s; split <;> simp [l]
  have inside (y) (h : y ∈ l) : y ∈ s := by unfold s; split <;> simp [h]
  have hx : x ∈ s := by unfold s; split <;> simp_all
  let I := fun y => y ∉ l ∨ ∃ i, e i = y ∧ p.1 i
  let O := fun y => ∃ i, e i = y ∧ p.2 i
  obtain ⟨z,out,_,h⟩ := ext s nd len I O False
  refine ⟨z,fun he => out (inside z ((mem z).mpr he)),?_,fun no =>
    (h x hx).1.mpr (Or.inl (fun hh => no ((mem x).mp hh)))⟩
  apply Prod.ext
  · funext i
    apply propext
    have hi := (mem _).mpr ⟨i,rfl⟩
    apply ((h _ (inside _ hi)).1).trans
    constructor
    · rintro (nmem | ⟨j,he,hj⟩)
      · exact False.elim (nmem hi)
      exact inj j i he ▸ hj
    exact fun hp => Or.inr ⟨i,rfl,hp⟩
  · funext i
    apply propext
    apply ((h _ (inside _ ((mem _).mpr ⟨i,rfl⟩))).2).trans
    constructor
    · rintro ⟨j,he,hj⟩
      exact inj j i he ▸ hj
    exact fun hp => ⟨i,rfl,hp⟩

theorem profile_image_with_fibres {R : Fin n → Fin n → Prop} (ext : extendsUpTo R (m+1))
    (S : Fin m → Fin m → Prop) :
    ∃ (e : Fin m → Fin n) (f : Fin n → ProfilePoint m),
      (∀ i j, e i = e j → i = j) ∧
      (∀ y, (¬ ∃ i, e i = y) → f y = .inr (boundaryOf R e y)) ∧
      mapsOnto R (profileFrame S) f := by
  classical
  obtain ⟨e,inj,edges⟩ := embed_prescribed _ ext S (by omega)
  let f (y) : ProfilePoint m :=
    if h : ∃ i, e i = y then .inl (Classical.choose h) else .inr (boundaryOf R e y)
  have old (i) : f (e i) = .inl i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [f,dite_eq_left h,inj _ _ (Classical.choose_spec h)]
  have fresh (y) (h : ¬ ∃ i, e i = y) : f y = .inr (boundaryOf R e y) := dite_eq_right h
  refine ⟨e,f,inj,fresh,?_,?_⟩
  · rintro (i | p)
    · exact ⟨_,old i⟩
    obtain ⟨x,_⟩ := ext [] (by simp) (by simp) (fun _ => False) (fun _ => False) False
    obtain ⟨z,hz,he,_⟩ := cell_hit ext inj p x
    exact ⟨z,(fresh z hz).trans (congrArg Sum.inr he)⟩
  intro x v
  constructor
  · intro edge
    cases v with
    | inl i =>
      refine ⟨e i,?_,old i⟩
      by_cases hx : ∃ j, e j = x
      · obtain ⟨j,rfl⟩ := hx
        rw [old] at edge
        exact (edges _ _).mpr edge
      rw [fresh x hx] at edge
      exact edge
    | inr p =>
      obtain ⟨z,hz,he,hit⟩ := cell_hit ext inj p x
      refine ⟨z,?_,(fresh z hz).trans (congrArg Sum.inr he)⟩
      by_cases hx : ∃ j, e j = x
      · obtain ⟨j,rfl⟩ := hx
        rw [old,← he] at edge
        exact edge
      exact hit hx
  · rintro ⟨y,hxy,rfl⟩
    by_cases hx : ∃ i, e i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [old]
      by_cases hy : ∃ j, e j = y
      · obtain ⟨j,rfl⟩ := hy
        rw [old]
        exact (edges i j).mp hxy
      rw [fresh y hy]
      exact hxy
    rw [fresh x hx]
    by_cases hy : ∃ j, e j = y
    · obtain ⟨j,rfl⟩ := hy
      rw [old]
      exact hxy
    rw [fresh y hy]
    exact True.intro

theorem profile_image {R : Fin n → Fin n → Prop} (ext : extendsUpTo R (m+1))
    (S : Fin m → Fin m → Prop) : ∃ f, mapsOnto R (profileFrame S) f := by
  obtain ⟨_,f,_,_,h⟩ := profile_image_with_fibres ext S
  exact ⟨f,h⟩

theorem fair_profile_image (S : Fin m → Fin m → Prop) :
    fairLimit (fun _ R => ∃ f, mapsOnto R (profileFrame S) f) :=
  fairTypical.mono (P := fun _ R => extendsUpTo R (m+1))
    (Q := fun _ R => ∃ f, mapsOnto R (profileFrame S) f)
    (fair_signed_extensions _) (fun _ _ h => profile_image h S)

theorem profile_valid (S : Fin m → Fin m → Prop) {a : Formula} (ha : fairFormula a) :
    valid (profileFrame S) a := by
  obtain ⟨_,_,⟨f,hf⟩,h⟩ := fairTypical.possible
    (P := fun _ R => (∃ f, mapsOnto R (profileFrame S) f) ∧ valid R a)
    (fairTypical.meet (P := fun _ R => ∃ f, mapsOnto R (profileFrame S) f)
      (Q := fun _ R => valid R a) (fair_profile_image S) ha)
  exact image_valid hf h

/-- A finite presentation in the same Fin k convention as finiteFrameProperty. -/
theorem index_list {X : Type} (l : List X) :
    ∃ k, k ≤ l.length ∧ ∃ f : Fin k → X, (∀ i j, f i = f j → i = j) ∧
      (∀ x, x ∈ l ↔ ∃ i, f i = x) := by
  induction l with
  | nil =>
    refine ⟨0,Nat.le_refl _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    simp
  | cons x l ih =>
    obtain ⟨k,le,f,inj,mem⟩ := ih
    by_cases hx : x ∈ l
    · refine ⟨k,by simp; omega,f,inj,?_⟩
      intro y
      rw [← mem,List.mem_cons]
      grind
    let g : Fin (k+1) → X := Fin.cases x f
    refine ⟨k+1,by simp [le],g,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · exact fun he => False.elim (hx ((mem _).mpr ⟨_,he.symm⟩))
      · exact fun he => False.elim (hx ((mem _).mpr ⟨_,he⟩))
      · exact fun he => congrArg Fin.succ (inj _ _ he)
    intro y
    rw [List.mem_cons,mem]
    constructor
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
    rintro ⟨i,rfl⟩
    cases i using Fin.cases
    · exact Or.inl rfl
    exact Or.inr ⟨_,rfl⟩

theorem profile_list (m : Nat) :
    ∃ l : List (ProfilePoint m), l.length = m+4^m ∧ ∀ x, x ∈ l := by
  let a := bitChoices (List.finRange m)
  have mem (p : Fin m → Prop) : p ∈ a := by
    obtain ⟨f,h,e⟩ := bit_choices_cover (List.finRange m) p
    have eq : f = p := funext (fun i => propext (e i (List.mem_finRange _)))
    exact eq ▸ h
  refine ⟨(List.finRange m).map Sum.inl ++ (grid a a).map Sum.inr,?_,?_⟩
  · simp [grid_length,a,bit_choices_length,← Nat.mul_pow]
  · rintro (i | p)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,(grid_mem _ _ _).mpr ⟨mem _,mem _⟩,rfl⟩)

theorem index_relation {X : Type} (R : X → X → Prop) (l : List X) (cover : ∀ x, x ∈ l) :
    ∃ k, k ≤ l.length ∧ ∃ S : Fin k → Fin k → Prop,
      (∀ a, valid R a ↔ valid S a) ∧ ∃ g, mapsOnto R S g := by
  obtain ⟨k,le,f,inj,mem⟩ := index_list l
  let S := fun i j => R (f i) (f j)
  have onto (x) := (mem x).mp (cover x)
  let g (x) := Classical.choose (onto x)
  have inv (x) : f (g x) = x := Classical.choose_spec (onto x)
  have rev (i) : g (f i) = i := inj _ _ (inv _)
  have h : mapsOnto S R f := by
    refine ⟨onto,fun i x => ⟨fun he => ⟨g x,?_,inv _⟩,?_⟩⟩
    · unfold S; rw [inv]; exact he
    rintro ⟨j,e,rfl⟩
    exact e
  have h' : mapsOnto R S g := by
    refine ⟨fun i => ⟨f i,rev i⟩,fun x i => ⟨fun he => ⟨f i,?_,rev _⟩,?_⟩⟩
    · unfold S at he; rw [inv] at he; exact he
    rintro ⟨y,e,rfl⟩
    unfold S; rw [inv,inv]; exact e
  exact ⟨k,le,S,(fun _ => ⟨image_valid h',image_valid h⟩),g,h'⟩

end RandomKripke
