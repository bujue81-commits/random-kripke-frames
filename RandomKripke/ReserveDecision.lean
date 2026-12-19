import RandomKripke.ReserveCriterion

/-! A bounded presentation of a countervaluation need not itself validate
the almost sure logic. Its row support, including the uniqueness of the
mark, suffices to transfer the failure under the target hypothesis. -/
namespace RandomKripke
open Formula

variable {d : Nat} {X : Type} {R : X → X → Prop} {V : Nat → X → Prop}
  {a b : Fin d} {T : Fin d → Formula} {f : Formula}

def reserveParts (T : Fin d → Formula) (f : Formula) :=
  parts f ++ (List.finRange d).flatMap (fun i => parts (dia (T i)))

def reservePresentation (a b : Fin d) (T : Fin d → Formula) (f : Formula) :=
  ∃ k, k ≤ 2^(reserveParts T f).length ∧
    ∃ (D : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop) (z : Fin k),
      let Q := fun i => holds D W (T i)
      reserveData a b D Q ∧ reservePass a b D Q ∧
      (∀ x y, Q b x → Q b y → x = y) ∧
      (∀ x y, D x y ↔ ∀ i, Q i y → reaches D (Q i) x) ∧ ¬ holds D W f z

/-- Filtration with both inclusions of exact records, independent of a guard. -/
theorem reserve_filter_rows (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (unique : ∀ x y, holds R V (T b) x → holds R V (T b) y → x = y)
    {z : X} (no : ¬ holds R V f z) :
    ∃ k, k ≤ 2^(reserveParts T f).length ∧
      ∃ (D : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop) (z : Fin k),
        let Q := fun i => holds D W (T i)
        let P := fun i => holds R V (T i)
        reserveIncluded R P D Q ∧ reserveIncluded D Q R P ∧
        (∀ x y, Q b x → Q b y → x = y) ∧
        (∀ x y, D x y ↔ ∀ i, Q i y → reaches D (Q i) x) ∧ ¬ holds D W f z := by
  classical
  let P := fun i => holds R V (T i)
  obtain ⟨k,le,c,onto,agree⟩ := type_index R V (reserveParts T f)
  let g (j) := Classical.choose (onto j)
  have inv (j) : c (g j) = j := Classical.choose_spec (onto j)
  have same (x) := agree (g (c x)) x (inv _)
  have incl (i) (u) (hu : u ∈ parts (T i)) : u ∈ reserveParts T f :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_cons_of_mem _ hu⟩)
  let D := fun i j => ∀ t, P t (g j) → reaches R (P t) (g i)
  let W := fun p j => V p (g j)
  let Q := fun i => holds D W (T i)
  have copy : copyRows R P D g := by
    intro i j
    constructor
    · rintro ⟨v,e,h⟩
      exact e i h
    rintro ⟨x,e,hx⟩
    refine ⟨c x,?_,(same x _ (incl i _ (self_part _))).mpr hx⟩
    intro t ht
    exact ⟨x,e,(same x _ (incl t _ (self_part _))).mp ht⟩
  have mem (i) : Q i = fun j => P i (g j) := by
    funext j
    apply propext
    exact copy_by_parts V g copy (closed i) (fun x =>
      ⟨c x,fun u hu => same x u (incl i u hu)⟩) j
  have hit (i j) : reaches D (Q i) j = reaches R (P i) (g j) := by
    rw [mem]
    exact propext (copy i j)
  have eq (j) : reserveRecord D Q j = reserveRecord R P (g j) :=
    Prod.ext (funext fun i => congrFun (mem i) j) (funext fun i => hit i j)
  have back : reserveIncluded D Q R P := fun j => ⟨_,eq j⟩
  have forward : reserveIncluded R P D Q := by
    intro x
    refine ⟨c x,?_⟩
    rw [eq]
    symm
    apply Prod.ext
    · exact funext fun i => propext (same x _ (incl i _ (self_part _)))
    exact funext fun i => propext (same x (dia (T i))
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange _,self_part _⟩)))
  refine ⟨k,le,D,W,c z,forward,back,?_,?_,?_⟩
  · intro x y hx hy
    have e := unique (g x) (g y) ((congrFun (mem b) x).mp hx) ((congrFun (mem b) y).mp hy)
    exact (inv x).symm.trans ((congrArg c e).trans (inv y))
  · intro x y
    change D x y ↔ ∀ i, Q i y → reaches D (Q i) x
    simp only [hit]
    simp only [mem,D]
  intro yes
  have truth := copy_by_parts V g copy test
    (fun x => ⟨c x,fun u hu => same x u (List.mem_append_left _ hu)⟩) (c z)
  exact no ((same z f (List.mem_append_left _ (self_part _))).mp (truth.mp yes))

theorem reserve_filter (closed : ∀ i, testsIn T (T i)) (test : testsIn T f)
    (data : reserveData a b R (fun i => holds R V (T i)))
    (pass : reservePass a b R (fun i => holds R V (T i)))
    (unique : ∀ x y, holds R V (T b) x → holds R V (T b) y → x = y)
    {z : X} (no : ¬ holds R V f z) :
    reservePresentation a b T f := by
  obtain ⟨k,le,D,W,y,forward,back,rest⟩ := reserve_filter_rows closed test unique no
  exact ⟨k,le,D,W,y,reserve_data_transfer forward back data,
    reserve_pass_transfer forward back pass,rest⟩

theorem reserve_failure_iff (ab : a ≠ b) (necessary : reserveNecessity a b)
    (targets : reserveTargets a b) (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (reserveGuard a b T f) ↔ reservePresentation a b T f := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro absent
    apply bad
    refine fairTypical.mono
      (P := fun _ R => markCapacity R ∧ ∀ P, reserveData a b R P → reservePass a b R P)
      (Q := fun _ R => valid R (reserveGuard a b T f))
      (fairTypical.meet (P := fun _ R => markCapacity R)
        (Q := fun _ R => ∀ P, reserveData a b R P → reservePass a b R P)
        fair_mark_capacity necessary) ?_
    intro n R h V z
    apply (implies_here_iff _ _ _ _ _).mpr
    intro guard
    have data := (reserve_condition_iff a b R V z T).mp guard
    exact Classical.byContradiction fun no => absent
      (reserve_filter closed test data (h.2 _ data) (reserve_unique_mark ab h.1 data) no)
  rintro ⟨n,_,R,V,z,data,pass,unique,_,no⟩ fair
  have bad : ¬ holds R V (reserveGuard a b T f) z :=
    fun yes => no ((implies_here_iff _ _ _ _ _).mp yes
      ((reserve_condition_iff a b R V z T).mpr data))
  obtain ⟨_,_,_,pos,copies⟩ := targets n R _ data pass (2^(parts (reserveGuard a b T f)).length)
  obtain ⟨_,_,sat,fail,_⟩ := supplied_failure (reserve_guard_tests a b closed test) V z bad
    (reserve_copies_supply unique pos copies)
  exact fail (sat _ fair)

end RandomKripke
