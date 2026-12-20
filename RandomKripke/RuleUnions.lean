import RandomKripke.LogSharp

/-! A fixed base mask and k generators give an exact reduction to k letters
on serial frames. For a positive image the three-letter trace rules need
all three generators, even when a constant base is allowed. -/

namespace RandomKripke
open ProfileRules

variable {d k n : Nat} {X : Type} {R : X → X → Prop} {g : Rule d}

def unionMask (C : Mask d) (F : Fin k → Mask d) (A : Mask k) : Mask d :=
  fun j => C j ∨ ∃ i, A i ∧ F i j

def inverseRule (g : Rule d) (C : Mask d) (F : Fin k → Mask d) : Rule k :=
  fun M H => g (unionMask C F M) (unionMask C F H)

def generatedBy (C : Mask d) (F : Fin k → Mask d) (P : Fin d → X → Prop) :=
  ∀ x, ∃ A, ∀ j, P j x ↔ unionMask C F A j

def generatedRule (k : Nat) (g : Rule d) (R : X → X → Prop) :=
  ∃ (C : Mask d) (F : Fin k → Mask d) (P : Fin d → X → Prop),
    generatedBy C F P ∧ satisfies g R P

theorem union_rule_transfer (serial : ∀ x, ∃ y, R x y)
    {C : Mask d} {F : Fin k → Mask d} {P : Fin d → X → Prop} {Q : Fin k → X → Prop}
    (eq : ∀ x j, P j x ↔ unionMask C F (fun i => Q i x) j) :
    satisfies g R P ↔ satisfies (inverseRule g C F) R Q := by
  have hit (x j) : reaches R (P j) x ↔ unionMask C F (fun i => reaches R (Q i) x) j := by
    constructor
    · rintro ⟨y,e,h⟩
      rcases (eq y j).mp h with c|⟨i,q,f⟩
      · exact Or.inl c
      exact Or.inr ⟨i,⟨y,e,q⟩,f⟩
    rintro (c|⟨i,⟨y,e,q⟩,f⟩)
    · obtain ⟨y,e⟩ := serial x
      exact ⟨y,e,(eq y j).mpr (Or.inl c)⟩
    exact ⟨y,e,(eq y j).mpr (Or.inr ⟨i,q,f⟩)⟩
  apply forall_congr'
  intro x
  rw [funext (fun j => propext (eq x j)),funext (fun j => propext (hit x j))]
  exact Iff.rfl

theorem generated_rule_iff (serial : ∀ x, ∃ y, R x y) :
    generatedRule k g R ↔ ∃ (C : Mask d) (F : Fin k → Mask d) (Q : Fin k → X → Prop),
      satisfies (inverseRule g C F) R Q := by
  constructor
  · rintro ⟨C,F,P,gen,sat⟩
    let Q (i : Fin k) (x : X) := Classical.choose (gen x) i
    exact ⟨C,F,Q,(union_rule_transfer serial (Q := Q) (C := C) (F := F)
      (fun x => Classical.choose_spec (gen x))).mp sat⟩
  rintro ⟨C,F,Q,sat⟩
  let P (j : Fin d) (x : X) := unionMask C F (fun i => Q i x) j
  exact ⟨C,F,P,fun x => ⟨fun i => Q i x,fun _ => Iff.rfl⟩,
    (union_rule_transfer serial (P := P) (fun _ _ => Iff.rfl)).mpr sat⟩

theorem union_recurrence_iff (k : Nat) (g : Rule d) :
    (¬ fairLimit (fun _ R => ¬ generatedRule k g R)) ↔
      ∃ (C : Mask d) (F : Fin k → Mask d),
        ¬ fairLimit (fun _ R => ¬ ∃ Q, satisfies (inverseRule g C F) R Q) := by
  let l := grid (List.finRange k) (List.finRange d)
  let U := fun (f : Fin k × Fin d → Prop) i j => f (i,j)
  let E := fun C (F : Fin k → Mask d) => (fun _ R => ¬ ∃ Q, satisfies (inverseRule g C F) R Q : LabelledEvent)
  have ser {n} {R : Fin n → Fin n → Prop} (step : twoSteps R) (x) : ∃ y, R x y := by
    obtain ⟨y,h,_⟩ := step x x
    exact ⟨y,h⟩
  constructor
  · intro recurs
    apply Classical.byContradiction
    intro no
    apply recurs
    let ts := grid (bitChoices (List.finRange d)) (bitChoices l)
    let ev := fun t : Mask d × (Fin k × Fin d → Prop) => E t.1 (U t.2)
    have each (t) (_ : t ∈ ts) : fairLimit (ev t) :=
      Classical.byContradiction (fun h => no ⟨_,_,h⟩)
    apply fairTypical.mono (P := fun n R => twoSteps R ∧ ∀ t ∈ ts, ev t n R)
      (Q := fun _ R => ¬ generatedRule k g R) (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun n R => ∀ t ∈ ts, ev t n R) fair_two_steps (fair_all_list _ _ each))
    rintro n R ⟨step,all⟩ h
    obtain ⟨C,F,Q,sat⟩ := (generated_rule_iff (ser step)).mp h
    obtain ⟨c,hc,ce⟩ := bit_choices_cover (List.finRange d) C
    obtain ⟨f,hf,fe⟩ := bit_choices_cover l (fun x => F x.1 x.2)
    have ec : c = C := funext fun j => propext (ce _ (List.mem_finRange j))
    have ef : U f = F := by
      funext i j
      exact propext (fe (i,j) ((grid_mem _ _ _).mpr ⟨List.mem_finRange i,List.mem_finRange j⟩))
    have bad : E c (U f) n R := all (c,f) ((grid_mem _ _ _).mpr ⟨hc,hf⟩)
    rw [ec,ef] at bad
    exact bad ⟨Q,sat⟩
  rintro ⟨C,F,recurs⟩ zero
  apply recurs
  apply fairTypical.mono (P := fun _ R => twoSteps R ∧ ¬ generatedRule k g R)
    (Q := E C F) (fairTypical.meet (P := fun _ R => twoSteps R)
      (Q := fun _ R => ¬ generatedRule k g R) fair_two_steps zero)
  rintro n R ⟨step,no⟩ ⟨Q,sat⟩
  exact no ((generated_rule_iff (ser step)).mpr ⟨C,F,Q,sat⟩)

def ruleImage (g : Rule d) :=
  ∃ (m : Nat) (D : Fin m → Fin m → Prop), positiveImage D ∧ ∃ P, satisfies g D P

theorem inverse_rule_image {C : Mask d} {F : Fin k → Mask d}
    (h : ruleImage (inverseRule g C F)) : ruleImage g := by
  obtain ⟨m,D,pos,Q,sat⟩ := h
  obtain ⟨z,centre⟩ := Classical.byContradiction (fun no => pos (fair_noncentral_zero D no))
  have ser (x) : ∃ y, D x y := ⟨z,(centre x).1⟩
  obtain ⟨_,_,P,_,hit⟩ := (generated_rule_iff (g := g) (k := k) ser).mpr ⟨C,F,Q,sat⟩
  exact ⟨m,D,pos,P,hit⟩

/-- The only hypothesis is the lower-arity local rule property. -/
theorem generated_rule_image (lower : ∀ t : Rule k,
    (¬ fairLimit (fun _ R => ¬ ∃ Q, satisfies t R Q)) → ruleImage t)
    (recurs : ¬ fairLimit (fun _ R => ¬ generatedRule k g R)) : ruleImage g := by
  obtain ⟨C,F,h⟩ := (union_recurrence_iff k g).mp recurs
  exact inverse_rule_image (lower (inverseRule g C F) h)

theorem trace_needs_three (u v : Bool) (step : twoSteps R) (cov : markCoverage R) (z : X) :
    ¬ generatedRule 2 (traceRule u v) R := by
  rintro ⟨C,F,P,gen,sat⟩
  obtain ⟨⟨b,hb⟩,dis,ind,hit⟩ := trace_of_rule z sat
  obtain ⟨c,_,cb⟩ := step b b
  have away : ¬ (P 1 c ∨ P 2 c) := fun h => ind _ _ h (Or.inr hb) cb
  have hc : P 0 c := (sat c).2.2.2.2.mpr (Or.inl ⟨b,cb,hb⟩)
  obtain ⟨a,_,ha⟩ := hit c ⟨b,cb,hb⟩
  obtain ⟨x,xa,_,miss⟩ := cov (P 1) (P 2) dis ind hit a b c ha hb
    (fun p => away (Or.inl p)) (fun p => away (Or.inr p)) False
  have nx : ¬ P 0 x := by
    intro p
    rcases (sat x).2.2.2.2.mp p with h|h|h
    · exact miss.mp h
    · exact ind _ _ (Or.inl h.2) (Or.inl ha) xa
    exact ind _ _ (Or.inr h.2) (Or.inl ha) xa
  obtain ⟨W,ew⟩ := gen x
  obtain ⟨A,ea⟩ := gen a
  obtain ⟨B,eb⟩ := gen b
  obtain ⟨T,et⟩ := gen c
  obtain ⟨i,ai,fi⟩ := ((ea 1).mp ha).resolve_left (fun h => away (Or.inl ((et 1).mpr (Or.inl h))))
  obtain ⟨j,bj,fj⟩ := ((eb 2).mp hb).resolve_left (fun h => away (Or.inr ((et 2).mpr (Or.inl h))))
  obtain ⟨l,tl,_⟩ := ((et 0).mp hc).resolve_left (fun h => nx ((ew 0).mpr (Or.inl h)))
  have ij : i ≠ j := fun e => dis b hb ((eb 1).mpr (Or.inr ⟨j,bj,e ▸ fi⟩))
  have il : i ≠ l := fun e => away (Or.inl ((et 1).mpr (Or.inr ⟨l,tl,e ▸ fi⟩)))
  have jl : j ≠ l := fun e => away (Or.inr ((et 2).mpr (Or.inr ⟨l,tl,e ▸ fj⟩)))
  omega

theorem trace_no_two_generators (u v : Bool) :
    fairLimit (fun n R => 0 < n → ¬ generatedRule 2 (traceRule u v) R) := by
  apply fairTypical.mono (P := fun _ R => twoSteps R ∧ markCoverage R)
    (Q := fun n R => 0 < n → ¬ generatedRule 2 (traceRule u v) R)
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := fun _ R => markCoverage R)
      fair_two_steps fair_mark_coverage)
  exact fun _ _ h hn => trace_needs_three u v h.1 h.2 ⟨0,hn⟩

theorem trace_no_two_image (u v : Bool) {D : Fin n → Fin n → Prop} (pos : positiveImage D) :
    ¬ generatedRule 2 (traceRule u v) D := by
  have centre := Classical.byContradiction (fun no => pos (fair_noncentral_zero D no))
  have step := centre_two_steps centre
  obtain ⟨x,_⟩ := centre
  exact trace_needs_three u v step (positive_mark_coverage pos) x

end RandomKripke
