import RandomKripke.ProfileFrame

/-! A finite centred counterframe to any nonvalidity of the countable
random frame. This intermediate frame need not itself validate the
almost sure logic. The size bound is independent of the valuation. -/

namespace RandomKripke
open Formula

def parts : Formula → List Formula
  | atom i => [atom i]
  | neg a => neg a :: parts a
  | dia a => dia a :: parts a
  | globalBox a => globalBox a :: parts a
  | conj a b => conj a b :: (parts a ++ parts b)

theorem self_part (a : Formula) : a ∈ parts a := by cases a <;> simp [parts]

variable {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)

theorem type_index (l : List Formula) :
    ∃ k, k ≤ 2^l.length ∧ ∃ f : X → Fin k,
      (∀ i, ∃ x, f x = i) ∧
      ∀ x y, f x = f y → ∀ a ∈ l, holds R V a x ↔ holds R V a y := by
  classical
  let trim := fun (p : Formula → Prop) a => a ∈ l ∧ p a
  let t := fun x => trim (fun a => holds R V a x)
  let all := (bitChoices l).map trim
  let used := all.filter (fun p => decide (∃ x, t x = p))
  have mem (p) : p ∈ used ↔ ∃ x, t x = p := by
    simp only [used,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨x,rfl⟩ := h
    obtain ⟨q,hq,eq⟩ := bit_choices_cover l (fun a => holds R V a x)
    apply List.mem_map.mpr
    refine ⟨q,hq,?_⟩
    funext a
    by_cases ha : a ∈ l <;> simp [trim,t,ha,eq]
  obtain ⟨k,le,e,inj,idx⟩ := index_list used
  have ex (x) : ∃ i, e i = t x := (idx _).mp ((mem _).mpr ⟨x,rfl⟩)
  let f := fun x => Classical.choose (ex x)
  have fe (x) : e (f x) = t x := Classical.choose_spec (ex x)
  refine ⟨k,?_,f,?_,?_⟩
  · have len : used.length ≤ all.length := List.length_filter_le _ _
    exact Nat.le_trans le (Nat.le_trans len (by simp [all,bit_choices_length]))
  · intro i
    obtain ⟨x,hx⟩ := (mem _).mp ((idx _).mpr ⟨i,rfl⟩)
    exact ⟨x,inj _ _ ((fe x).trans hx)⟩
  · intro x y h a ha
    have eq : t x = t y := by rw [← fe,← fe,h]
    simpa [t,trim,ha] using (congrFun eq a).to_iff

theorem filter_centre (hc : hasCentre R) {a : Formula} (bad : ¬ valid R a) :
    ∃ k, k ≤ 2^(parts a).length ∧ ∃ S : Fin k → Fin k → Prop, hasCentre S ∧ ¬ valid S a := by
  obtain ⟨W,hW⟩ := Classical.not_forall.mp bad
  obtain ⟨z,hz⟩ := Classical.not_forall.mp hW
  obtain ⟨k,le,f,onto,agree⟩ := type_index R W (parts a)
  let S := fun i j => ∃ x y, f x = i ∧ f y = j ∧ R x y
  let U := fun p i => ∃ x, f x = i ∧ W p x
  have truth (b : Formula) (sub : ∀ d ∈ parts b, d ∈ parts a) (x : X) :
      holds S U b (f x) ↔ holds R W b x := by
    have hb := sub b (self_part b)
    induction b generalizing x with
    | atom p =>
      constructor
      · rintro ⟨y,eq,hy⟩
        exact (agree y x eq _ hb).mp hy
      exact fun hx => ⟨x,rfl,hx⟩
    | neg b ih =>
      have inc := fun d hd => sub d (List.mem_cons_of_mem _ (show d ∈ parts b from hd))
      exact not_congr (ih inc x (inc _ (self_part b)))
    | conj b c ih jh =>
      have left (d) (hd : d ∈ parts b) := sub d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
      have right (d) (hd : d ∈ parts c) := sub d (List.mem_cons_of_mem _ (List.mem_append_right _ hd))
      exact and_congr (ih left x (left _ (self_part b))) (jh right x (right _ (self_part c)))
    | dia b ih =>
      have inc (d) (hd : d ∈ parts b) := sub d (List.mem_cons_of_mem _ hd)
      have ht (y) := ih inc y (inc _ (self_part b))
      constructor
      · rintro ⟨j,⟨w,y,ew,rfl,edge⟩,hy⟩
        exact (agree w x ew _ hb).mp ⟨y,edge,(ht y).mp hy⟩
      · rintro ⟨y,edge,hy⟩
        exact ⟨f y,⟨x,y,rfl,rfl,edge⟩,(ht y).mpr hy⟩
    | globalBox b ih =>
      have inc (d) (hd : d ∈ parts b) := sub d (List.mem_cons_of_mem _ hd)
      have ht (y) := ih inc y (inc _ (self_part b))
      constructor
      · exact fun h y => (ht y).mp (h (f y))
      · intro h i
        obtain ⟨y,rfl⟩ := onto i
        exact (ht y).mpr (h y)
  refine ⟨k,le,S,?_,fun h => hz ((truth a (fun _ h => h) z).mp (h U (f z)))⟩
  obtain ⟨c,hc⟩ := hc
  refine ⟨f c,?_⟩
  intro i
  obtain ⟨y,rfl⟩ := onto i
  exact ⟨⟨y,c,rfl,rfl,(hc y).1⟩,⟨c,y,rfl,rfl,(hc y).2⟩⟩

theorem finite_centre_of_base_failure {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {a : Formula} (bad : ¬ valid B a) :
    ∃ k, k ≤ 2^(parts a).length ∧ ∃ S : Fin k → Fin k → Prop, hasCentre S ∧ ¬ valid S a := by
  obtain ⟨W,hW⟩ := Classical.not_forall.mp bad
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hW
  obtain ⟨l,_,stable⟩ := centre_markers B W a
  obtain ⟨n,hn⟩ := list_bounded_nat l
  obtain ⟨c,_,_,h⟩ := ext n (fun _ => True) (fun _ => True) True
  have links (y) (hy : y ∈ l) : B y c ∧ B c y :=
    ⟨(h y (hn y hy)).1.mpr trivial,(h y (hn y hy)).2.mpr trivial⟩
  have hc : hasCentre (completeAt B c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩⟩
  exact filter_centre _ hc (fun hv => hx ((stable c links x).mp (hv W x)))

end RandomKripke
