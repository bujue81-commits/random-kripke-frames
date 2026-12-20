import RandomKripke.ProfileRules
import RandomKripke.MarkFivePositive
import RandomKripke.ReserveSupport

/-! A two-operand example attains the leading logarithmic coefficient.
Its least positive counterimage has five points. -/
namespace RandomKripke
open Formula
variable {X : Type} {n : Nat} {R : X → X → Prop} {V : Nat → X → Prop}

def traceExclusion :=
  let a := atom 0
  let b := atom 1
  neg (conj (somewhere b) (globalBox
    (conj (neg (conj a b))
      (conj (craigArrow (levelOr a b) (neg (levelOr (dia a) (dia b))))
        (craigArrow (dia b) (dia a))))))

def traceTests (i : Fin 2) := atom i.val

theorem trace_operands : operandsOf traceTests traceExclusion := by
  constructor
  · simp [traceExclusion,testsIn,craigArrow,levelOr,somewhere,traceTests]
  intro i
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl <;>
    simp [traceExclusion,parts,traceTests,craigArrow,levelOr]

def tracePair (R : X → X → Prop) (A B : X → Prop) :=
  (∃ x, B x) ∧ (∀ x, B x → ¬ A x) ∧
    (∀ x y, (A x ∨ B x) → (A y ∨ B y) → ¬ R x y) ∧
    (∀ x, reaches R B x → reaches R A x)

theorem trace_exclusion_iff (x : X) :
    ¬ holds R V traceExclusion x ↔ tracePair R (V 0) (V 1) := by
  simp only [traceExclusion,holds,Classical.not_not,somewhere,Classical.not_forall,level_or_iff,
    craig_arrow_iff]
  constructor
  · rintro ⟨ex,h⟩
    refine ⟨ex,fun y hb ha => (h y).1 ⟨ha,hb⟩,?_,fun y => (h y).2.2⟩
    intro y z hy hz e
    exact (h y).2.1 hy (hz.imp (fun a => ⟨z,e,a⟩) (fun b => ⟨z,e,b⟩))
  rintro ⟨ex,dis,ind,hit⟩
  refine ⟨ex,fun y => ⟨fun h => dis y h.2 h.1,?_,hit y⟩⟩
  rintro hy (⟨z,e,a⟩|⟨z,e,b⟩)
  · exact ind y z hy (Or.inl a) e
  exact ind y z hy (Or.inr b) e

theorem trace_five_fails : ¬ valid markFive traceExclusion := by
  let W := fun i x => if i = 0 then x = (0 : Fin 5) else x = 2
  intro h
  apply (trace_exclusion_iff 0).mpr _ (h W _)
  simp [tracePair,W,markFive,reaches]
  decide

theorem trace_profile_valid {m : Nat} (D : Fin m → Fin m → Prop) :
    valid (profileFrame D) traceExclusion := by
  intro U x
  apply Classical.byContradiction
  intro bad
  obtain ⟨⟨b,hb⟩,dis,ind,hit⟩ := (trace_exclusion_iff x).mp bad
  have free (p : Boundary m) : ¬ (U 0 (.inr p) ∨ U 1 (.inr p)) :=
    fun h => ind _ _ h h trivial
  cases b with
  | inr p => exact free _ (Or.inr hb)
  | inl i =>
    let z : ProfilePoint m := .inr (fun _ => True, fun j => j = i)
    obtain ⟨y,e,a⟩ := hit z ⟨.inl i,rfl,hb⟩
    cases y with
    | inr p => exact free _ (Or.inl a)
    | inl j =>
      change j = i at e
      exact dis _ hb (e ▸ a)

theorem trace_no_light : fairLimit (fun n G => ¬ lightFailure traceTests traceExclusion n G) := by
  apply Classical.byContradiction
  intro recurs
  obtain ⟨_,D,_,fail⟩ := (light_failure_iff trace_operands).mp recurs
  exact fail (trace_profile_valid D)

theorem independent_upper (n : Nat) : 2^n.log2 *
    eventCount (n := n) (bigBlank (n.log2+2)) ≤ wordCount n := by
  apply scaled_union _ (big_blank_count _ _) (Nat.le_of_lt Nat.lt_log2_self)
  rw [show n.log2+2 = (n.log2+1)+1 by omega,Nat.add_mul (n.log2+1) 1,Nat.one_mul]
  omega

theorem fair_independent_upper :
    fairLimit (fun n G => ∀ S : Fin n → Prop, (∀ x y, S x → S y → ¬ G x y) →
      (pointsOf S).length ≤ n.log2+1) := by
  intro k _
  refine ⟨2^k,?_⟩
  intro n hn
  have rate : 2^n.log2 * fairFailures (fun n G =>
      ∀ S : Fin n → Prop, (∀ x y, S x → S y → ¬ G x y) →
      (pointsOf S).length ≤ n.log2+1) n ≤ wordCount n := by
    apply Nat.le_trans _ (independent_upper n)
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro w no S ind
    apply Nat.le_of_not_gt
    intro big
    apply no
    exact ⟨(pointsOf S).take (n.log2+2),by simp [Nat.min_eq_left (by omega :
      n.log2+2 ≤ (pointsOf S).length)], List.Pairwise.take (points_nodup _),
      fun x hx y hy => ind x y (points_mem.mp (List.mem_of_mem_take hx))
        (points_mem.mp (List.mem_of_mem_take hy))⟩
  have ln := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn))).mpr hn
  have strict := Nat.lt_of_le_of_lt ln (Nat.lt_two_pow_self (n := n.log2))
  apply Nat.lt_of_mul_lt_mul_left (a := 2^n.log2)
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right strict
    (show 0 < wordCount n from Nat.two_pow_pos _))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left k rate

theorem trace_log_band :
    fairLimit (fun n G => ∀ V z, ¬ holds G V traceExclusion z →
      let u := (pointsOf (fun x => V 0 x ∨ V 1 x)).length
      fanWidth 2 n - 4 < u ∧ u ≤ n.log2+1) := by
  refine fairTypical.mono (P := fun n G => (¬ lightFailure traceTests traceExclusion n G) ∧
    ∀ S : Fin n → Prop, (∀ x y, S x → S y → ¬ G x y) → (pointsOf S).length ≤ n.log2+1)
    (Q := fun n G => ∀ V z, ¬ holds G V traceExclusion z →
      let u := (pointsOf (fun x => V 0 x ∨ V 1 x)).length
      fanWidth 2 n - 4 < u ∧ u ≤ n.log2+1)
    (fairTypical.meet (P := fun n G => ¬ lightFailure traceTests traceExclusion n G)
      (Q := fun n G => ∀ S : Fin n → Prop, (∀ x y, S x → S y → ¬ G x y) →
        (pointsOf S).length ≤ n.log2+1) trace_no_light fair_independent_upper) ?_
  rintro n G ⟨no,upper⟩ U z bad
  have pair := (trace_exclusion_iff _).mp bad
  refine ⟨?_,upper _ pair.2.2.1⟩
  have big : logMass (fun i => holds G U (traceTests i)) :=
    Classical.byContradiction (fun le => no ⟨U,z,bad,le⟩)
  apply Nat.lt_of_lt_of_le big
  apply points_cover
  rintro x ⟨i,hx,_⟩
  apply points_mem.mpr
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl
  · exact Or.inl hx
  exact Or.inr hx

theorem trace_pair_size {G : Fin n → Fin n → Prop} {A B : Fin n → Prop}
    (pos : positiveImage G) (h : tracePair G A B) : 5 ≤ n := by
  obtain ⟨⟨b,hb⟩,dis,ind,hit⟩ := h
  have step : twoSteps G := centre_two_steps
    (Classical.byContradiction (fun no => pos (fair_noncentral_zero G no)))
  obtain ⟨u,_,ub⟩ := step b b
  obtain ⟨a,_,ha⟩ := hit u ⟨b,ub,hb⟩
  let S := fun x => A x ∨ B x
  have outside : ∃ x, ¬ S x ∧ ¬ reaches G S x := by
    apply Classical.byContradiction
    intro no
    have kernel (x) : S x ↔ ¬ reaches G S x := by
      constructor
      · rintro hx ⟨y,e,hy⟩
        exact ind _ _ hx hy e
      exact fun miss => Classical.byContradiction (fun out => no ⟨x,out,miss⟩)
    apply pos
    apply fairTypical.mono (P := fun _ R => ¬ missedCycle R 1)
      (Q := fun _ R => ¬ ∃ f, mapsOnto R G f) (fair_missed_cycle 1 (by decide))
    rintro m R free ⟨f,onto⟩
    apply free
    obtain ⟨x,hx⟩ := onto.1 b
    refine ⟨fun _ y => S (f y),fun _ => ⟨x,by change S (f x); rw [hx]; exact Or.inr hb⟩,
      fun i j ne => (ne (Subsingleton.elim _ _)).elim,?_⟩
    intro i y
    apply (kernel _).trans
    apply not_congr
    constructor
    · rintro ⟨z,e,hz⟩
      obtain ⟨v,g,rfl⟩ := (onto.2 y z).mp e
      exact ⟨v,g,hz⟩
    rintro ⟨z,e,hz⟩
    exact ⟨_,(onto.2 y _).mpr ⟨z,e,rfl⟩,hz⟩
  obtain ⟨c,hc,blank⟩ := outside
  have cov := positive_mark_coverage pos A B dis ind hit a b c ha hb
    (fun p => hc (Or.inl p)) (fun p => hc (Or.inr p))
  obtain ⟨v,va,_,no⟩ := cov False
  have ab : a ≠ b := fun eq => dis b hb (eq ▸ ha)
  have ac : a ≠ c := fun eq => hc (Or.inl (eq ▸ ha))
  have bc : b ≠ c := fun eq => hc (Or.inr (eq ▸ hb))
  have away (x y) (e : G x y) (hy : S y) : a ≠ x ∧ b ≠ x ∧ c ≠ x :=
    ⟨fun eq => ind _ _ (Or.inl ha) hy (eq.symm ▸ e),
     fun eq => ind _ _ (Or.inr hb) hy (eq.symm ▸ e),
     fun eq => blank ⟨y,eq.symm ▸ e,hy⟩⟩
  obtain ⟨av,bv,cv⟩ := away v a va (Or.inl ha)
  obtain ⟨au,bu,cu⟩ := away u b ub (Or.inr hb)
  have vu : v ≠ u := fun eq => no.mp ⟨b,eq.symm ▸ ub,hb⟩
  have nd : [a,b,c,v,u].Nodup := by simp [ab,ac,bc,av,bv,cv,au,bu,cu,vu]
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simpa using le

theorem trace_exclusion_sharp :
    ¬ fairFormula traceExclusion ∧ validatesTheory markFive fairFormula ∧
    ¬ valid markFive traceExclusion ∧
    ∀ m (G : Fin m → Fin m → Prop), validatesTheory G fairFormula →
      ¬ valid G traceExclusion → 5 ≤ m := by
  refine ⟨fun h => trace_five_fails (mark_five_theory _ h),mark_five_theory,trace_five_fails,?_⟩
  intro m G sat fail
  obtain ⟨U,no⟩ := Classical.not_forall.mp fail
  obtain ⟨x,hx⟩ := Classical.not_forall.mp no
  exact trace_pair_size ((positive_image_iff G (Nat.zero_lt_of_lt x.isLt)).mpr sat)
    ((trace_exclusion_iff x).mp hx)

def traceVal (i : Nat) (x : Fin 5) := (i = 0 ∧ x = 0) ∨ (i = 1 ∧ x = 2)

theorem trace_letters (i : Nat) : i ∈ atomList traceExclusion ↔ i = 0 ∨ i = 1 := by
  simp [traceExclusion,atomList,craigArrow,levelOr,somewhere]
  grind

theorem first_round_hit {x y : X} (eq : refineColour R V 1 x = refineColour R V 1 y)
    (i : Nat) : reaches R (V i) x ↔ reaches R (V i) y := by
  have forward (s t : X) (same : refineColour R V 1 s = refineColour R V 1 t)
      (h : reaches R (V i) s) : reaches R (V i) t := by
    obtain ⟨v,e,p⟩ := h
    obtain ⟨w,r,c⟩ := (refine_hits same (refineColour R V 0 v)).mp ⟨v,e,rfl⟩
    exact ⟨w,r,(refine_atoms c i).mpr p⟩
  exact ⟨forward _ _ eq,forward _ _ eq.symm⟩

theorem trace_round_one : colourStable markFive traceVal 1 := by
  intro x y eq
  have sep : ∀ u v : Fin 5,
      (traceVal 0 u ↔ traceVal 0 v) → (traceVal 1 u ↔ traceVal 1 v) →
      (reaches markFive (traceVal 0) u ↔ reaches markFive (traceVal 0) v) →
      (reaches markFive (traceVal 1) u ↔ reaches markFive (traceVal 1) v) → u = v := by
    simp [traceVal,reaches,markFive]
    decide
  have e := sep x y (Iff.of_eq (refine_atoms eq 0)) (Iff.of_eq (refine_atoms eq 1))
    (first_round_hit eq 0) (first_round_hit eq 1)
  rw [e]

theorem trace_stable_threshold (d : Nat) :
    (¬ fairLimit (fun n G => ¬ stableFailure traceExclusion d n G)) ↔ 1 ≤ d := by
  constructor
  · intro recurs
    apply Nat.le_of_not_gt
    intro low
    have zero : d = 0 := by omega
    subst d
    have small : ¬ fairLimit (fun n G => ¬ refinedFailure traceExclusion 4 n G) := by
      intro none
      apply recurs
      apply fairTypical.mono (P := fun n G => ¬ refinedFailure traceExclusion 4 n G)
        (Q := fun n G => ¬ stableFailure traceExclusion 0 n G) none
      rintro n G no ⟨U,z,bad,sub,stable⟩
      have two : onAlphabet (conj (atom 0) (atom 1)) U := by
        intro i x h
        simpa [atomList] using (trace_letters i).mp (sub i x h)
      have bound := stable_colour_bound two stable 4
      change colourBound G U 4 (bitChoices (atomList (conj (atom 0) (atom 1)))).length at bound
      rw [bit_choices_length] at bound
      exact no ⟨U,z,bad,bound⟩
    obtain ⟨k,le,D,pos,bad⟩ := (bounded_refutation_iff _ _).mpr small
    obtain ⟨U,no⟩ := Classical.not_forall.mp bad
    obtain ⟨x,hx⟩ := Classical.not_forall.mp no
    have := trace_pair_size pos ((trace_exclusion_iff x).mp hx)
    omega
  intro le none
  apply mark_five_positive
  apply fairTypical.mono (P := fun n G => ¬ stableFailure traceExclusion d n G)
    (Q := fun _ G => ¬ ∃ f, mapsOnto G markFive f) none
  rintro n G no ⟨f,hf⟩
  obtain ⟨z,hz⟩ := hf.1 0
  have fail : ¬ holds markFive traceVal traceExclusion 0 := by
    apply (trace_exclusion_iff _).mpr
    simp [tracePair,traceVal,reaches,markFive]
    decide
  apply no
  refine ⟨fun i x => traceVal i (f x),z,?_,?_,stable_later (d := 1) ?_ le⟩
  · rw [pullback hf,hz]
    exact fail
  · intro i x h
    exact (trace_letters i).mpr (h.imp And.left And.left)
  intro x y eq
  rw [refine_pullback hf,refine_pullback hf] at eq ⊢
  exact trace_round_one _ _ eq

/-- Bit 0 names the sources hitting B, with optional inclusion of A and B.
The other two bits name A and B respectively. -/
def traceRule (u v : Bool) : ProfileRules.Rule 3 := fun M H =>
  H 0 ∧ ¬ (M 1 ∧ M 2) ∧ ((M 1 ∨ M 2) → ¬ (H 1 ∨ H 2)) ∧
    (H 2 → H 1) ∧ (M 0 ↔ H 2 ∨ (u = true ∧ M 1) ∨ (v = true ∧ M 2))

theorem trace_of_rule {u v : Bool} {P : Fin 3 → X → Prop} (z : X)
    (sat : ProfileRules.satisfies (traceRule u v) R P) : tracePair R (P 1) (P 2) := by
  have step (x : X) (c : P 0 x) (away : ¬ (P 1 x ∨ P 2 x)) : reaches R (P 2) x := by
    rcases (sat x).2.2.2.2.mp c with h | h | h
    · exact h
    · exact False.elim (away (Or.inl h.2))
    exact False.elim (away (Or.inr h.2))
  refine ⟨?_,fun x b a => (sat x).2.1 ⟨a,b⟩,?_,fun x => (sat x).2.2.2.1⟩
  · obtain ⟨x,_,c⟩ := (sat z).1
    have hit : ∃ y, reaches R (P 2) y := by
      by_cases p : P 1 x ∨ P 2 x
      · obtain ⟨y,e,cy⟩ := (sat x).1
        refine ⟨y,step y cy (fun h => (sat x).2.2.1 p ?_)⟩
        exact h.imp (fun a => ⟨y,e,a⟩) (fun b => ⟨y,e,b⟩)
      exact ⟨x,step x c p⟩
    obtain ⟨_,y,_,b⟩ := hit
    exact ⟨y,b⟩
  intro x y p h e
  exact (sat x).2.2.1 p (h.imp (fun a => ⟨y,e,a⟩) (fun b => ⟨y,e,b⟩))

theorem rule_of_trace (u v : Bool) (step : twoSteps R) {A B : X → Prop}
    (h : tracePair R A B) : ∃ P, ProfileRules.satisfies (traceRule u v) R P := by
  let C := fun x => reaches R B x ∨ (u = true ∧ A x) ∨ (v = true ∧ B x)
  let P : Fin 3 → X → Prop := fun i => if i = 0 then C else if i = 1 then A else B
  obtain ⟨⟨b,hb⟩,dis,ind,hit⟩ := h
  refine ⟨P,fun x => ⟨?_,fun ab => dis x ab.2 ab.1,?_,hit x,Iff.rfl⟩⟩
  · obtain ⟨y,e,f⟩ := step x b
    exact ⟨y,e,Or.inl ⟨b,f,hb⟩⟩
  rintro p (⟨y,e,a⟩|⟨y,e,q⟩)
  · exact ind x y p (Or.inl a) e
  exact ind x y p (Or.inr q) e

theorem trace_rule_iff (u v : Bool) (step : twoSteps R) (z : X) :
    (∃ P, ProfileRules.satisfies (traceRule u v) R P) ↔ ¬ valid R traceExclusion := by
  constructor
  · rintro ⟨P,sat⟩ ok
    let V : Nat → X → Prop := fun i => if i = 0 then P 1 else P 2
    exact (trace_exclusion_iff (V := V) z).mpr (trace_of_rule z sat) (ok V z)
  intro bad
  obtain ⟨V,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨x,h⟩ := Classical.not_forall.mp bad
  exact rule_of_trace u v step ((trace_exclusion_iff x).mp h)

theorem trace_rule_sharp (u v : Bool) :
    ¬ ProfileRules.accepts (traceRule u v) ∧
    (∃ P, ProfileRules.satisfies (traceRule u v) markFive P) ∧
    ∀ m (D : Fin m → Fin m → Prop), positiveImage D →
      (∃ P, ProfileRules.satisfies (traceRule u v) D P) → 5 ≤ m := by
  refine ⟨?_,?_,?_⟩
  · intro ok
    obtain ⟨m,D,P,sat⟩ := (profile_rule_iff _).mpr ok
    let x : ProfilePoint m := .inr (fun _ => True, fun _ => False)
    let V : Nat → ProfilePoint m → Prop := fun i => if i = 0 then P 1 else P 2
    exact (trace_exclusion_iff (V := V) x).mpr (trace_of_rule x sat) (trace_profile_valid D V x)
  · have step : twoSteps markFive := by
      intro i j
      exact ⟨4,by simp [markFive],by revert j; unfold markFive; decide⟩
    exact (trace_rule_iff u v step 0).mpr trace_five_fails
  rintro m D pos ⟨P,sat⟩
  have centre := Classical.byContradiction (fun no => pos (fair_noncentral_zero D no))
  obtain ⟨x,_⟩ := centre
  exact trace_pair_size pos (trace_of_rule x sat)

end RandomKripke
