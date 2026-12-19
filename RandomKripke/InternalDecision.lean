import RandomKripke.ReserveInternal
import RandomKripke.ReserveDecision

/-! A finite presentation theorem for partial internal hits. Both
probability premises are explicit in internal_failure_iff. -/
namespace RandomKripke
open Formula
variable {d : Nat} {a b : Fin d} {X Y : Type}
  {R : X → X → Prop} {P : Fin d → X → Prop}
  {D : Y → Y → Prop} {Q : Fin d → Y → Prop}

theorem internal_data_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (data : internalData a b R P) : internalData a b D Q := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨x,h⟩ := data.1 i
    obtain ⟨y,e⟩ := toD x
    exact ⟨y,((reserve_record_eq e).1 i).mp h⟩
  · intro y
    obtain ⟨x,e⟩ := toR y
    obtain ⟨mem,hit⟩ := reserve_record_eq e
    simpa only [mem,hit] using data.2.1 x
  rintro M ⟨y,hy⟩
  obtain ⟨x,e⟩ := toR y
  obtain ⟨z,hz⟩ := data.2.2 M ⟨x,by simpa only [(reserve_record_eq e).1] using hy⟩
  obtain ⟨w,ew⟩ := toD z
  obtain ⟨mem,hit⟩ := reserve_record_eq ew
  exact ⟨w,by simpa only [seesMask,mem,hit] using hz⟩

theorem internal_required_transfer (toD : reserveIncluded R P D Q)
    (toR : reserveIncluded D Q R P) {I : Fin d → Prop} (req : internalRequired a b R P I) :
    internalRequired a b D Q I := by
  rcases req with full | ⟨⟨p,pat⟩,join,all⟩
  · exact Or.inl full
  refine Or.inr ⟨⟨p,reserve_pattern_transfer toD pat⟩,⟨join.1,join.2.1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := join.2.2 i hi
    obtain ⟨y,e⟩ := toD x
    exact ⟨y,by simpa only [(reserve_record_eq e).1] using hx⟩
  intro y safe
  obtain ⟨x,e⟩ := toR y
  simpa only [(reserve_record_eq e).1] using all x (reserve_safe_transfer toR toD e safe)

theorem internal_pass_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (pass : internalPass a b R P) : internalPass a b D Q := by
  intro I req
  obtain ⟨⟨x,hx⟩,y,safe,seen,all⟩ := pass I (internal_required_transfer toR toD req)
  obtain ⟨u,eu⟩ := toD x
  obtain ⟨v,ev⟩ := toD y
  obtain ⟨mu,hu⟩ := reserve_record_eq eu
  obtain ⟨mv,hv⟩ := reserve_record_eq ev
  refine ⟨⟨u,by simpa only [seesMask,mu,hu] using hx⟩,v,reserve_safe_transfer toD toR ev safe,
    by simpa only [seesMask,hv] using seen,?_⟩
  intro w live
  obtain ⟨z,ez⟩ := toR w
  obtain ⟨mz,hz⟩ := reserve_record_eq ez
  simpa only [mv,hz] using all z (by simpa only [mz] using live)

def internalPresentation (a b : Fin d) (T : Fin d → Formula) (f : Formula) :=
  ∃ k, k ≤ 2^(reserveParts T f).length ∧
    ∃ (D : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop) (z : Fin k),
      let Q := fun i => holds D W (T i)
      internalData a b D Q ∧ internalPass a b D Q ∧
      (∀ x y, Q b x → Q b y → x = y) ∧
      (∀ x y, D x y ↔ ∀ i, Q i y → reaches D (Q i) x) ∧ ¬ holds D W f z

theorem internal_failure_iff (ab : a ≠ b) (necessary : internalNecessity a b)
    (targets : internalTargets a b) {T : Fin d → Formula} {f : Formula}
    (closed : ∀ i, testsIn T (T i)) (test : testsIn T f) :
    ¬ fairFormula (internalGuard a b T f) ↔ internalPresentation a b T f := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro absent
    apply bad
    refine fairTypical.mono
      (P := fun _ R => markCapacity R ∧ ∀ P, internalData a b R P → internalExtension a b R P)
      (Q := fun _ R => valid R (internalGuard a b T f))
      (fairTypical.meet (P := fun _ R => markCapacity R)
        (Q := fun _ R => ∀ P, internalData a b R P → internalExtension a b R P)
        fair_mark_capacity necessary) ?_
    intro n R h V z
    apply (implies_here_iff _ _ _ _ _).mpr
    intro guard
    have data := (internal_condition_iff a b R V z T).mp guard
    have pass := internal_forced data (h.2 _ data)
    apply Classical.byContradiction
    intro no
    obtain ⟨k,le,D,W,y,forward,back,rest⟩ :=
      reserve_filter_rows closed test (internal_unique_mark ab h.1 data) no
    exact absent ⟨k,le,D,W,y,internal_data_transfer forward back data,
      internal_pass_transfer forward back pass,rest⟩
  rintro ⟨n,_,R,V,z,data,pass,unique,_,no⟩ fair
  have bad : ¬ holds R V (internalGuard a b T f) z :=
    fun yes => no ((implies_here_iff _ _ _ _ _).mp yes
      ((internal_condition_iff a b R V z T).mpr data))
  obtain ⟨_,_,_,pos,copies⟩ := targets n R _ data pass unique (2^(parts (internalGuard a b T f)).length)
  obtain ⟨_,_,sat,fail,_⟩ := supplied_failure (internal_guard_tests a b closed test) V z bad
    (reserve_copies_supply unique pos copies)
  exact fail (sat _ fair)

end RandomKripke
