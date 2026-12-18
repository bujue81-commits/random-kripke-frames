import RandomKripke.ColourCapacity
import RandomKripke.RootedRowReduction

/-! Exact equivalence of the unrestricted FMP with the demand problem
of ColourCapacity, over nonempty frames. -/

namespace RandomKripke
open Formula

def allTests (d : Nat) : Restriction d := fun n _ _ => 0 < n

theorem colours_of_named_rows (d : Nat) (l : Nat → List Formula)
    (letters : ∀ b j, j < d+b → atom j ∈ l b)
    (hits : ∀ b j, j < d → dia (atom j) ∈ l b)
    (full : ∀ b, fairLimit (imageRows true (l b))) :
    colouredPrinciple (allTests d) := by
  classical
  intro b
  refine fairTypical.mono (P := imageRows true (l b))
    (Q := fun n R => ∀ P, allTests d n R P →
      ∀ t, t ≤ b → ∀ c : Fin n → Fin t,
      ∃ (k : Nat) (D : Fin k → Fin k → Prop) (Q : Fin d → Fin k → Prop)
        (u : Fin k → Fin t), positiveImage D ∧
        (∀ x, ∃ y, colourRow R P c D Q u x y) ∧
        (∀ y, ∃ x, colourRow R P c D Q u x y)) (full b) ?_
  intro n R ok P hn t ht c
  let V := fun (j : Nat) x => if h : j < d then P ⟨j,h⟩ x else j = d + (c x).val
  obtain ⟨k,D,W,pos,_,back,forward⟩ := ok V ⟨0,hn⟩
  let u := fun y => c (Classical.choose (back y))
  let Q := fun (i : Fin d) => W i.val
  have agree (x y) (e : observeSame (l b) R V x D W y) :
      colourRow R P c D Q u x y := by
    constructor
    · let j := d + (c x).val
      have mem := letters b j (by unfold j; omega)
      have same := Classical.choose_spec (back y)
      have notlt : ¬ j < d := by unfold j; omega
      have h := (same _ mem).mpr
        ((e _ mem).mp (by simp only [holds,V,dite_eq_right notlt]; rfl))
      change V j (Classical.choose (back y)) at h
      simp only [V,dite_eq_right notlt] at h
      exact Fin.ext (Nat.add_left_cancel h)
    intro i
    have p : V i.val = P i := by funext z; simp [V,i.isLt]
    refine ⟨?_,?_⟩
    · change P i x ↔ W i.val y
      rw [← p]
      exact e _ (letters b i.val (by omega))
    change reaches R (P i) x ↔ reaches D (W i.val) y
    rw [← p]
    exact e _ (hits b i.val i.isLt)
  refine ⟨k,D,Q,u,pos,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := forward rfl x
    exact ⟨y,agree _ _ h⟩
  intro y
  obtain ⟨x,h⟩ := back y
  exact ⟨x,agree _ _ h⟩

theorem colours_of_exact_rows (full : rowProperty true) (d : Nat) :
    colouredPrinciple (allTests d) := by
  refine colours_of_named_rows d (fun b => rowBits (List.range (d+b))) ?_ ?_ (fun _ => full _)
  · exact fun _ _ h => (bit_members (List.mem_range.mpr h)).1
  exact fun b j h => (bit_members (l := List.range (d+b)) (i := j) (List.mem_range.mpr (by omega))).2

theorem fmp_iff_all_capacities (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ d, capacityPrinciple (allTests d) := by
  constructor
  · exact fun h d => coloured_capacity
      (colours_of_exact_rows ((fmp_iff_row_property u true).mp h) d)
  intro all
  apply (fmp_iff_row_property u false).mpr
  intro l
  let d := l.length
  refine fairTypical.mono
    (P := fun n G => ∀ P, allTests d n G P → supplies G P (2^(rowBits l).length))
    (Q := imageRows false (rowBits l)) (all d _) ?_
  intro n G h V x
  let P := fun i : Fin d => V (l.get i)
  obtain ⟨t,le,c,_,same⟩ := type_index G V (rowBits l)
  obtain ⟨k,D,f,pos,cover,hit⟩ := h P (Nat.zero_lt_of_lt x.isLt) t le c
  let W := fun j z => V j (f z)
  have eq (y) : observeSame (rowBits l) G V (f y) D W y := by
    have forBit (i) (hi : i ∈ l) : reaches G (V i) (f y) ↔ reaches D (W i) y := by
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
      exact (hit j y).symm
    have sub (s : List Nat) (inc : ∀ i ∈ s, i ∈ l) :
        observeSame (rowBits s) G V (f y) D W y := by
      induction s with
      | nil => intro a e; simp [rowBits] at e
      | cons j s ih =>
        intro a ha
        simp only [rowBits,List.mem_cons] at ha
        rcases ha with rfl | rfl | he
        · exact Iff.rfl
        · exact forBit j (inc j List.mem_cons_self)
        exact ih (fun i mem => inc i (List.mem_cons_of_mem _ mem)) _ he
    exact sub l (fun _ a => a)
  obtain ⟨y,hy⟩ := cover x
  exact ⟨k,D,W,pos,⟨y,fun a ha => (same _ _ hy a ha).symm.trans (eq y a ha)⟩,
    fun z => ⟨f z,eq z⟩,fun e => False.elim (Bool.false_ne_true e)⟩

theorem fmp_iff_coloured_principle (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ d, colouredPrinciple (allTests d) := by
  exact ⟨fun h => colours_of_exact_rows ((fmp_iff_row_property u true).mp h),
    fun h => (fmp_iff_all_capacities u).mpr (fun d => coloured_capacity (h d))⟩

end RandomKripke
