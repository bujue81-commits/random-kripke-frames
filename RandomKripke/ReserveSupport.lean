import RandomKripke.TwoTraceLimit

/-! A necessary capacity bound for supports with an independent pair of
disjoint tests. The other tests and their hit patterns are unrestricted. -/
namespace RandomKripke

def markCapacity {X : Type} (R : X → X → Prop) :=
  ∀ A B : X → Prop, (∀ x, B x → ¬ A x) →
    (∀ u v, (A u ∨ B u) → (A v ∨ B v) → ¬ R u v) →
    (∀ u, reaches R B u → reaches R A u) →
    ∀ x y, B x → B y → x = y

theorem trace_capacity {X : Type} (R : X → X → Prop) :
    twoTraceProperty R → markCapacity R := by
  intro prop A B dis ind hit x y hx hy
  apply Classical.byContradiction
  intro ne
  let S := fun z => A z ∨ B z
  have no (t) (ht : B t) : ¬ singletonTrace R S t := by
    rintro ⟨u,e,only⟩
    obtain ⟨v,h,hv⟩ := hit u ⟨t,e,ht⟩
    exact dis t ht ((only v (Or.inl hv) h) ▸ hv)
  exact (prop S ind x y (Or.inr hx) (Or.inr hy) ne).elim (no x hx) (no y hy)

theorem fair_mark_capacity : fairLimit (fun _ R => markCapacity R) :=
  fairTypical.mono (P := fun _ R => twoTraceProperty R) (Q := fun _ R => markCapacity R)
    fair_two_trace (fun _ R => trace_capacity R)

theorem mark_capacity_image {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {f : X → Y} (onto : mapsOnto R D f) (cap : markCapacity R) : markCapacity D := by
  intro A B dis ind hit x y hx hy
  obtain ⟨i,rfl⟩ := onto.1 x
  obtain ⟨j,rfl⟩ := onto.1 y
  apply congrArg f
  refine cap (fun z => A (f z)) (fun z => B (f z)) (fun z => dis (f z)) ?_ ?_ i j hx hy
  · intro u v a b e
    exact ind _ _ a b ((onto.2 u _).mpr ⟨v,e,rfl⟩)
  rintro u ⟨v,e,b⟩
  obtain ⟨t,h,a⟩ := hit _ ⟨_,(onto.2 u _).mpr ⟨v,e,rfl⟩,b⟩
  obtain ⟨z,r,rfl⟩ := (onto.2 u t).mp h
  exact ⟨z,r,a⟩

theorem positive_mark_capacity {m : Nat} {D : Fin m → Fin m → Prop}
    (pos : positiveImage D) : markCapacity D := by
  apply Classical.byContradiction
  intro no
  apply pos
  apply fairTypical.mono (P := fun _ R => markCapacity R)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R D f) fair_mark_capacity
  rintro _ _ cap ⟨_,onto⟩
  exact no (mark_capacity_image onto cap)

/-- Prescribe the mark bit while reaching a core point and any fixed
point outside the independent union. This applies to each reserve colour. -/
def markCoverage {X : Type} (R : X → X → Prop) :=
  ∀ A B : X → Prop, (∀ x, B x → ¬ A x) →
    (∀ u v, (A u ∨ B u) → (A v ∨ B v) → ¬ R u v) →
    (∀ u, reaches R B u → reaches R A u) →
    ∀ a b c, A a → B b → ¬ A c → ¬ B c →
      ∀ p : Prop, ∃ z, R z a ∧ R z c ∧ (reaches R B z ↔ p)

theorem mark_coverage_of_extensions {X : Type} {R : X → X → Prop}
    (cap : markCapacity R) (ext : extendsUpTo R 3) : markCoverage R := by
  intro A B dis ind hit a b c ha hb ca cb p
  have ab : a ≠ b := fun e => dis b hb (e ▸ ha)
  have ac : a ≠ c := fun e => ca (e ▸ ha)
  have bc : b ≠ c := fun e => cb (e ▸ hb)
  obtain ⟨z,_,_,edges⟩ := ext [a,b,c] (by simp [ab,ac,bc]) (by simp)
    (fun _ => False) (fun u => u ≠ b ∨ p) False
  refine ⟨z,(edges a (by simp)).2.mpr (Or.inl ab),
    (edges c (by simp)).2.mpr (Or.inl bc.symm),?_⟩
  have bit : R z b ↔ p := by simpa using (edges b (by simp)).2
  constructor
  · rintro ⟨v,e,hv⟩
    exact bit.mp (cap A B dis ind hit v b hv hb ▸ e)
  exact fun h => ⟨b,bit.mpr h,hb⟩

theorem fair_mark_coverage : fairLimit (fun _ R => markCoverage R) :=
  fairTypical.mono (P := fun _ R => markCapacity R ∧ extendsUpTo R 3)
    (Q := fun _ R => markCoverage R)
    (fairTypical.meet (P := fun _ R => markCapacity R) (Q := fun _ R => extendsUpTo R 3)
      fair_mark_capacity (fair_signed_extensions 3))
    (fun _ _ h => mark_coverage_of_extensions h.1 h.2)

theorem mark_coverage_image {X Y : Type} {R : X → X → Prop} {D : Y → Y → Prop}
    {f : X → Y} (onto : mapsOnto R D f) (cov : markCoverage R) : markCoverage D := by
  intro A B dis ind hit a b c ha hb ca cb p
  obtain ⟨i,rfl⟩ := onto.1 a
  obtain ⟨j,rfl⟩ := onto.1 b
  obtain ⟨k,rfl⟩ := onto.1 c
  have pull (P : Y → Prop) (z : X) :
      reaches D P (f z) ↔ reaches R (fun v => P (f v)) z := by
    constructor
    · rintro ⟨u,e,h⟩
      obtain ⟨v,r,rfl⟩ := (onto.2 z u).mp e
      exact ⟨v,r,h⟩
    rintro ⟨v,e,h⟩
    exact ⟨_,(onto.2 z _).mpr ⟨v,e,rfl⟩,h⟩
  obtain ⟨z,u,v,bit⟩ := cov (fun x => A (f x)) (fun x => B (f x)) (fun x => dis (f x))
    (fun x y hx hy e => ind _ _ hx hy ((onto.2 x _).mpr ⟨y,e,rfl⟩))
    (fun x h => (pull A x).mp (hit _ ((pull B x).mpr h))) i j k ha hb ca cb p
  exact ⟨f z,(onto.2 z _).mpr ⟨i,u,rfl⟩,(onto.2 z _).mpr ⟨k,v,rfl⟩,(pull B z).trans bit⟩

theorem positive_mark_coverage {m : Nat} {D : Fin m → Fin m → Prop}
    (pos : positiveImage D) : markCoverage D := by
  apply Classical.byContradiction
  intro no
  apply pos
  apply fairTypical.mono (P := fun _ R => markCoverage R)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R D f) fair_mark_coverage
  rintro _ _ cov ⟨_,onto⟩
  exact no (mark_coverage_image onto cov)

end RandomKripke
