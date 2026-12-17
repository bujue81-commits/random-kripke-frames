import RandomKripke.CentreTransfer

/-! A finite frame admits a separator from the countable base with at most
d distinct local tests exactly when d empty rectangles can cover the frame.
The language includes the universal modality. -/

namespace RandomKripke
open Formula

/-- A list of at most d distinct diamond operands, presented by a table.
Entries may repeat and unused entries are allowed. -/
def testsIn {d : Nat} (T : Fin d → Formula) : Formula → Prop
  | atom _ => True
  | neg a | globalBox a => testsIn T a
  | conj a b => testsIn T a ∧ testsIn T b
  | dia a => (∃ i, T i = a) ∧ testsIn T a

def blockedAt {X : Type} (R : X → X → Prop) (A : X → Prop) (c : X) :=
  ((∃ y, A y) ∧ (∃ x, ¬ ∃ y, R x y ∧ A y)) ∧ (A c ∨ ¬ ∃ y, R c y ∧ A y)

/-- Row sides can always be enlarged to all rows missing the column side.
Empty entries contribute no vertices, so a smaller cover may be padded. -/
def rectangleCover {X : Type} (R : X → X → Prop) (d : Nat) :=
  ∃ A : Nat → X → Prop, ∀ c, ∃ i : Fin d, blockedAt R (A i.val) c

theorem unblocked_preserves {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)
    {d : Nat} {T : Fin d → Formula} {c : X}
    (hc : ∀ i, ¬ blockedAt R (holds R V (T i)) c) (a : Formula) (ha : testsIn T a) :
    ∀ x, holds (completeAt R c) V a x ↔ holds R V a x := by
  induction a with
  | atom _ => exact fun _ => Iff.rfl
  | neg a ih => exact fun x => not_congr (ih ha x)
  | globalBox a ih => exact fun _ => forall_congr' (ih ha)
  | conj a b ia ib => exact fun x => and_congr (ia ha.1 x) (ib ha.2 x)
  | dia a ih =>
    obtain ⟨⟨i,hi⟩,ht⟩ := ha
    have h := hc i
    rw [hi] at h
    intro x
    constructor
    · rintro ⟨y,he,hy⟩
      have hya := (ih ht y).mp hy
      apply Classical.byContradiction
      intro hx
      rcases he with edge | rfl | rfl
      · exact hx ⟨y,edge,hya⟩
      · exact h ⟨⟨⟨y,hya⟩,⟨x,hx⟩⟩, Or.inr hx⟩
      · exact h ⟨⟨⟨y,hya⟩,⟨x,hx⟩⟩, Or.inl hya⟩
    · rintro ⟨y,he,hy⟩
      exact ⟨y,Or.inl he,(ih ht y).mpr hy⟩

theorem separator_forces_cover {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {n d : Nat} {R : Fin n → Fin n → Prop} {a : Formula} {T : Fin d → Formula}
    (ht : testsIn T a) (hb : valid B a) (hr : ¬ valid R a) : rectangleCover R d := by
  obtain ⟨V,hv⟩ := Classical.not_forall.mp hr
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hv
  refine ⟨fun i => if h : i < d then holds R V (T ⟨i,h⟩) else fun _ => False,?_⟩
  intro c
  apply Classical.byContradiction
  intro he
  have hc (i : Fin d) : ¬ blockedAt R (holds R V (T i)) c := by
    intro h
    exact he ⟨i,by simpa [i.isLt] using h⟩
  have cent : hasCentre (completeAt R c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨f,hf⟩ := (extension_image_iff ext _).mpr cent
  exact hx ((unblocked_preserves R V hc a ht x).mp (image_valid hf hb V x))

def somewhere (a : Formula) := neg (globalBox (neg a))

def freeAt (i : Nat) : Formula :=
  neg (conj (conj (somewhere (atom i)) (neg (globalBox (dia (atom i)))))
    (neg (conj (neg (atom i)) (dia (atom i)))))

def rectangleFormula (d : Nat) :=
  somewhere (allIndices fun i : Fin d => freeAt i.val)

theorem rectangle_tests (d : Nat) :
    testsIn (fun i : Fin d => atom i.val) (rectangleFormula d) := by
  let T := fun i : Fin d => atom i.val
  have h (l : List (Fin d)) : testsIn T (andOver (fun i => freeAt i.val) l) := by
    induction l with
    | nil => simp [andOver,testsIn]
    | cons i l ih =>
      refine ⟨?_,ih⟩
      have e : ∃ j, T j = atom i.val := ⟨i,rfl⟩
      simp [freeAt,somewhere,testsIn,e]
  exact h (List.finRange d)

theorem rectangle_holds {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)
    (d : Nat) (x : X) :
    holds R V (rectangleFormula d) x ↔ ∃ c, ∀ i : Fin d, ¬ blockedAt R (V i.val) c := by
  have h (a : Formula) (z : X) :
      holds R V (somewhere a) z ↔ ∃ y, holds R V a y := by
    simp [somewhere,holds,Classical.not_forall]
  rw [rectangleFormula,h]
  apply exists_congr
  intro c
  rw [all_indices_iff]
  apply forall_congr'
  intro i
  simp only [freeAt,holds,h,blockedAt,Classical.not_forall,Classical.not_and_iff_not_or_not,
    Classical.not_not]

theorem rectangle_central_valid {X : Type} {R : X → X → Prop}
    (hc : hasCentre R) (d : Nat) : valid R (rectangleFormula d) := by
  obtain ⟨c,hc⟩ := hc
  intro V x
  refine (rectangle_holds R V d x).mpr ⟨c,?_⟩
  rintro i ⟨⟨⟨y,hy⟩,⟨z,hz⟩⟩,h | h⟩
  · exact hz ⟨c,(hc z).1,h⟩
  · exact h ⟨y,(hc y).2,hy⟩

theorem rectangle_base_valid {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (d : Nat) : valid B (rectangleFormula d) := by
  intro V x
  obtain ⟨l,_,mark⟩ := centre_markers B V (rectangleFormula d)
  obtain ⟨n,hn⟩ := list_bounded_nat l
  obtain ⟨c,_,_,hc⟩ := ext n (fun _ => True) (fun _ => True) True
  have links (y : Nat) (hy : y ∈ l) : B y c ∧ B c y :=
    ⟨(hc y (hn y hy)).1.mpr True.intro,(hc y (hn y hy)).2.mpr True.intro⟩
  have cent : hasCentre (completeAt B c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩⟩
  exact (mark c links x).mp (rectangle_central_valid cent d V x)

theorem rectangle_cost_iff {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {n : Nat} (hn : 0 < n) (R : Fin n → Fin n → Prop) (d : Nat) :
    (∃ a, (∃ T : Fin d → Formula, testsIn T a) ∧ valid B a ∧ ¬ valid R a) ↔
      rectangleCover R d := by
  constructor
  · rintro ⟨a,⟨T,ht⟩,hb,hr⟩
    exact separator_forces_cover ext ht hb hr
  · rintro ⟨A,hA⟩
    refine ⟨rectangleFormula d,⟨_,rectangle_tests d⟩,rectangle_base_valid ext d,?_⟩
    intro hv
    obtain ⟨c,hc⟩ := (rectangle_holds R A d ⟨0,hn⟩).mp (hv _ _)
    obtain ⟨i,hi⟩ := hA c
    exact hc i hi

end RandomKripke
