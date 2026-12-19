import RandomKripke.ReserveTransfer
import RandomKripke.ReserveSparse

/-! Pass and the guard depend only on the exact support. Hence the
probability exclusion suffices for the reverse direction on all positive
images, even when the witnessing assignments depend on the sample. -/
namespace RandomKripke
variable {d : Nat} {a b : Fin d} {X Y : Type} {R : X → X → Prop} {P : Fin d → X → Prop}
  {D : Y → Y → Prop} {Q : Fin d → Y → Prop}

def reserveIncluded (R : X → X → Prop) (P : Fin d → X → Prop)
    (D : Y → Y → Prop) (Q : Fin d → Y → Prop) :=
  ∀ x, ∃ y, reserveRecord R P x = reserveRecord D Q y

theorem reserve_record_eq {x : X} {y : Y}
    (e : reserveRecord R P x = reserveRecord D Q y) :
    (∀ i, P i x = Q i y) ∧ (∀ i, reaches R (P i) x = reaches D (Q i) y) :=
  ⟨fun i => congrFun (congrArg Prod.fst e) i,fun i => congrFun (congrArg Prod.snd e) i⟩

theorem reserve_data_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (data : reserveData a b R P) : reserveData a b D Q := by
  constructor
  · intro i
    obtain ⟨x,h⟩ := data.1 i
    obtain ⟨y,e⟩ := toD x
    exact ⟨y,((reserve_record_eq e).1 i).mp h⟩
  intro y
  obtain ⟨x,e⟩ := toR y
  obtain ⟨mem,hit⟩ := reserve_record_eq e
  simpa only [seesMask,mem,hit] using data.2 x

theorem reserve_pattern_transfer (toD : reserveIncluded R P D Q) {I : Fin d → Prop} {p : Prop}
    (pat : reservePattern a b R P I p) : reservePattern a b D Q I p := by
  obtain ⟨x,h⟩ := pat
  obtain ⟨y,e⟩ := toD x
  obtain ⟨mem,hit⟩ := reserve_record_eq e
  exact ⟨y,by simpa only [mem,hit] using h⟩

theorem reserve_safe_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    {x : X} {y : Y} (e : reserveRecord R P x = reserveRecord D Q y)
    (safe : reserveSafe a b R P x) : reserveSafe a b D Q y := by
  have mem := (reserve_record_eq e).1
  refine ⟨by simpa only [mem] using safe.1,by simpa only [mem] using safe.2.1,
    by simpa only [mem] using safe.2.2.1,?_⟩
  intro I join sub p
  apply reserve_pattern_transfer toD
  refine safe.2.2.2 I ⟨join.1,join.2.1,?_⟩ (by simpa only [mem]) p
  intro i hi
  obtain ⟨z,hz⟩ := join.2.2 i hi
  obtain ⟨w,ew⟩ := toR z
  exact ⟨w,by simpa only [(reserve_record_eq ew).1] using hz⟩

theorem reserve_pass_transfer (toD : reserveIncluded R P D Q) (toR : reserveIncluded D Q R P)
    (pass : reservePass a b R P) : reservePass a b D Q := by
  constructor
  · obtain ⟨x,hx⟩ := pass.1
    obtain ⟨y,e⟩ := toD x
    exact ⟨y,reserve_safe_transfer toD toR e hx⟩
  rintro ⟨p,hp⟩ i ia ib
  obtain ⟨x,hx,safe⟩ := pass.2 ⟨p,reserve_pattern_transfer toR hp⟩ i ia ib
  obtain ⟨y,e⟩ := toD x
  exact ⟨y,((reserve_record_eq e).1 i).mp hx,reserve_safe_transfer toD toR e safe⟩

theorem reserve_pullback {f : X → Y} (onto : mapsOnto R D f) (Q : Fin d → Y → Prop) :
    reserveIncluded R (fun i x => Q i (f x)) D Q ∧
    reserveIncluded D Q R (fun i x => Q i (f x)) := by
  have eq (x) : reserveRecord R (fun i z => Q i (f z)) x = reserveRecord D Q (f x) := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    apply propext
    change reaches R (fun z => Q i (f z)) x ↔ reaches D (Q i) (f x)
    constructor
    · rintro ⟨v,e,h⟩
      exact ⟨_,(onto.2 x _).mpr ⟨v,e,rfl⟩,h⟩
    rintro ⟨u,e,h⟩
    obtain ⟨v,r,rfl⟩ := (onto.2 x u).mp e
    exact ⟨v,r,h⟩
  refine ⟨fun x => ⟨_,eq x⟩,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto.1 y
  exact ⟨x,(eq x).symm⟩

theorem reserve_positive_pass {m : Nat} {S : Fin m → Fin m → Prop} {T : Fin d → Fin m → Prop}
    (necessary : reserveNecessity a b) (pos : positiveImage S) (data : reserveData a b S T) :
    reservePass a b S T := by
  apply Classical.byContradiction
  intro no
  apply pos
  apply fairTypical.mono (P := fun _ G => ∀ U, reserveData a b G U → reservePass a b G U)
    (Q := fun _ G => ¬ ∃ f, mapsOnto G S f) necessary
  rintro _ G good ⟨_,onto⟩
  obtain ⟨u,v⟩ := reserve_pullback onto T
  exact no (reserve_pass_transfer u v (good _ (reserve_data_transfer v u data)))

theorem reserve_support_iff {n : Nat} {G : Fin n → Fin n → Prop} {U : Fin d → Fin n → Prop}
    (necessary : reserveNecessity a b) (targets : reserveTargets a b)
    (data : reserveData a b G U) (l : Nat) :
    reservePass a b G U ↔ ∃ (k : Nat) (S : Fin k → Fin k → Prop) (T : Fin d → Fin k → Prop),
      positiveImage S ∧ reserveCopies b G U S T l := by
  refine ⟨fun h => targets _ _ _ data h l,?_⟩
  rintro ⟨_,S,T,pos,back,forward,_⟩
  have rev : reserveIncluded S T G U := by
    intro y
    obtain ⟨x,e⟩ := back y
    exact ⟨x,e.symm⟩
  exact reserve_pass_transfer rev forward (reserve_positive_pass necessary pos
    (reserve_data_transfer forward rev data))

end RandomKripke
