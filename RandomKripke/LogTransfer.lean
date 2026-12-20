import RandomKripke.LogOperands
import RandomKripke.Stabilization

/-! Compress a compatible valuation to its subformula types before building
a profile frame. In particular a single small-union failure on a regular
sample gives a fixed counterimage occurring with probability tending to one. -/
namespace RandomKripke
open Formula

variable {X Y : Type} {n m d : Nat} {R : X → X → Prop}
  {V : Nat → X → Prop} {T : Fin d → Formula} {a : Formula}

def operandsOf (T : Fin d → Formula) (a : Formula) :=
  testsIn T a ∧ ∀ i, dia (T i) ∈ parts a

def quotientEdges (R : X → X → Prop) (c : X → Y) (i j : Y) :=
  ∃ x y, c x = i ∧ c y = j ∧ R x y

theorem subpart_of_part {b : Formula} (h : b ∈ parts a) : ∀ e ∈ parts b, e ∈ parts a := by
  induction a with
  | atom i => simp [parts] at h; subst b; exact fun _ e => e
  | neg f ih | dia f ih | globalBox f ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact fun _ e => e
    exact fun e he => List.mem_cons_of_mem _ (ih mem _ he)
  | conj f g ih jh =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact fun _ e => e
    rcases List.mem_append.mp mem with l | r
    · exact fun _ he => List.mem_cons_of_mem _ (List.mem_append_left _ (ih l _ he))
    exact fun _ he => List.mem_cons_of_mem _ (List.mem_append_right _ (jh r _ he))

theorem quotient_truth {c : X → Y} (onto : ∀ i, ∃ x, c x = i)
    (agree : ∀ x y, c x = c y → ∀ b ∈ parts a, holds R V b x ↔ holds R V b y)
    {W : Nat → Y → Prop} (atoms : ∀ x i, atom i ∈ parts a → (W i (c x) ↔ V i x)) :
    ∀ b ∈ parts a, ∀ x, holds (quotientEdges R c) W b (c x) ↔ holds R V b x := by
  suffices ∀ b, (∀ e ∈ parts b, e ∈ parts a) →
      ∀ x, holds (quotientEdges R c) W b (c x) ↔ holds R V b x by
    exact fun b hb => this b (subpart_of_part hb)
  intro b
  induction b with
  | atom i => exact fun s x => atoms x i (s _ (self_part _))
  | neg f ih =>
    intro s x
    exact not_congr (ih (fun _ h => s _ (List.mem_cons_of_mem _ h)) x)
  | conj f g ih jh =>
    intro s x
    exact and_congr (ih (fun _ h => s _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))) x)
      (jh (fun _ h => s _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))) x)
  | globalBox f ih =>
    intro s x
    have eq := ih (fun _ h => s _ (List.mem_cons_of_mem _ h))
    constructor
    · exact fun h y => (eq y).mp (h _)
    intro h j
    obtain ⟨y,rfl⟩ := onto j
    exact (eq y).mpr (h y)
  | dia f ih =>
    intro s x
    have eq := ih (fun _ h => s _ (List.mem_cons_of_mem _ h))
    constructor
    · rintro ⟨_,⟨u,v,hu,rfl,e⟩,hv⟩
      exact (agree u x hu _ (s _ (self_part _))).mp ⟨v,e,(eq v).mp hv⟩
    rintro ⟨y,e,hy⟩
    exact ⟨c y,⟨x,y,rfl,rfl,e⟩,(eq y).mpr hy⟩

variable {G : Fin n → Fin n → Prop} {U : Nat → Fin n → Prop}

theorem compatible_projection {D : Fin m → Fin m → Prop} {P : Fin d → Fin n → Prop}
    {Q : Fin d → Fin m → Prop} {L : Fin d → Prop} {c : Fin n → Fin m}
    (onto : ∀ y, ∃ x, c x = y) (mem : ∀ j x, Q j (c x) ↔ P j x)
    (hit : ∀ j x, reaches D (Q j) (c x) ↔ reaches G (P j) x)
    (ok : compatible G P L) : compatible D Q L := by
  constructor
  · intro O
    obtain ⟨z,safe,eq⟩ := ok.1 (O ∘ c)
    refine ⟨c z,fun j h => ⟨(safe j ((mem _ _).mp h)).1,?_⟩,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := onto y
      exact (hit _ _).mpr ((safe j ((mem _ _).mp h)).2 x)
    intro j
    rw [hit,eq]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨x,h,p⟩
      exact ⟨c x,h,(mem _ _).mpr p⟩
    rintro ⟨y,h,q⟩
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,h,(mem _ _).mp q⟩
  intro j hj
  obtain ⟨z,hz,safe,all⟩ := ok.2 j hj
  exact ⟨c z,(mem _ _).mpr hz,fun i h => safe i ((mem _ _).mp h),
    fun i hi => (hit _ _).mpr (all i hi)⟩

def profileBound (a : Formula) :=
  let b := 2^(parts a).length
  b+4^b

def profileRefutes (a : Formula) :=
  ∃ (m : Nat) (S : Fin m → Fin m → Prop), m ≤ 2^(parts a).length ∧ ¬ valid (profileFrame S) a

theorem compact_profile (ops : operandsOf T a) {z : Fin n} (bad : ¬ holds G U a z)
    {L : Fin d → Prop} (ok : compatible G (fun j => holds G U (T j)) L) :
    profileRefutes a := by
  obtain ⟨m,le,c,onto,agree⟩ := type_index G U (parts a)
  let D := quotientEdges G c
  let W := fun i j => U i (Classical.choose (onto j))
  have eq := quotient_truth (R := G) (V := U) (W := W) onto agree
    (fun x i hi => agree _ x (Classical.choose_spec (onto _)) (atom i) hi)
  have comp : compatible D (fun j => holds D W (T j)) L :=
    compatible_projection (c := c) onto
      (fun j => eq (T j) (by
        have h := ops.2 j
        exact subpart_of_part h _ (List.mem_cons_of_mem _ (self_part _))))
      (fun j => eq (dia (T j)) (ops.2 j)) ok
  obtain ⟨p,old,copy⟩ := assignment_sufficient comp
  refine ⟨m,D,le,fun val => bad ((eq _ (self_part _) _).mp ?_)⟩
  have h := (lift_tests W p old copy ops.1 (.inl (c z))).mp (val _ _)
  rwa [old] at h

def lightFailure (T : Fin d → Formula) (a : Formula) : LabelledEvent :=
  fun _ G => ∃ U z, ¬ holds G U a z ∧ ¬ logMass (fun j => holds G U (T j))

theorem profile_of_light (ops : operandsOf T a) (reg : logRegular d n G)
    (fail : lightFailure T a n G) : profileRefutes a := by
  obtain ⟨U,z,bad,h⟩ := fail
  exact compact_profile ops bad (log_compatible reg _ h)

theorem profile_of_recurrent_light (ops : operandsOf T a)
    (recurs : ¬ fairLimit (fun n G => ¬ lightFailure T a n G)) : profileRefutes a := by
  apply Classical.byContradiction
  intro no
  apply recurs
  apply fairTypical.mono (P := logRegular d) (Q := fun n G => ¬ lightFailure T a n G)
    (fair_log_regular d)
  exact fun _ _ reg fail => no (profile_of_light ops reg fail)

theorem compact_counterframe (h : profileRefutes a) :
    ∃ k, k ≤ profileBound a ∧ ∃ S : Fin k → Fin k → Prop,
      validatesTheory S fairFormula ∧ ¬ valid S a ∧
      fairLimit (fun _ R => ∃ f, mapsOnto R S f) := by
  obtain ⟨m,S,le,bad⟩ := h
  obtain ⟨k,lk,D,ok⟩ := index_profile_failure bad
  exact ⟨k,Nat.le_trans lk (Nat.add_le_add le (Nat.pow_le_pow_right (by decide) le)),D,ok⟩

theorem compact_stable_failure (h : profileRefutes a) :
    fairLimit (stableFailure a (profileBound a)) := by
  obtain ⟨k,le,D,_,bad,images⟩ := compact_counterframe h
  apply fairTypical.mono (P := fun _ R => ∃ f, mapsOnto R D f)
    (Q := stableFailure a (profileBound a)) images
  rintro n G ⟨_,onto⟩
  obtain ⟨U,z,no,sub,st⟩ := stable_failure_of_image onto bad
  exact ⟨U,z,no,sub,stable_later st le⟩

theorem log_obstruction (ops : operandsOf T a)
    (none : ¬ ∃ (m : Nat) (D : Fin m → Fin m → Prop), positiveImage D ∧ ¬ valid D a) :
    fairLimit (fun _ G => ∀ U z, ¬ holds G U a z →
      logMass (fun i => holds G U (T i))) := by
  apply fairTypical.mono (P := logRegular d)
    (Q := fun _ G => ∀ U z, ¬ holds G U a z →
      logMass (fun i => holds G U (T i))) (fair_log_regular d)
  intro n G reg U z bad
  apply Classical.byContradiction
  intro small
  have h := profile_of_light ops reg ⟨U,z,bad,small⟩
  obtain ⟨k,_,D,sat,fail,_⟩ := compact_counterframe h
  have pos : 0 < k := by
    obtain ⟨_,f⟩ := Classical.not_forall.mp fail
    obtain ⟨x,_⟩ := Classical.not_forall.mp f
    exact Nat.zero_lt_of_lt x.isLt
  exact none ⟨k,D,(positive_image_iff D pos).mpr sat,fail⟩

/-- A failure of FMP must persist in the logarithmic regime for every
list consisting of all and only the local diamond operands. -/
theorem fmp_iff_log_mass (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, ¬ fairFormula a →
        (∀ d (T : Fin d → Formula), operandsOf T a →
          fairLimit (fun n G => ¬ lightFailure T a n G)) →
        ∃ j, ¬ fairLimit (fun n G => ¬ stableFailure a j n G) := by
  rw [fmp_stabilization_iff]
  constructor
  · exact fun h a fail _ => h a fail
  intro h a fail
  apply Classical.byContradiction
  intro bad
  apply bad
  apply h a fail
  intro d T ops
  have no := fun pos => bad ((positive_refutation_iff_stable a).mp pos)
  apply fairTypical.mono (P := fun _ G => ∀ U z, ¬ holds G U a z →
      logMass (fun i => holds G U (T i))) (Q := fun n G => ¬ lightFailure T a n G)
      (log_obstruction ops no)
  rintro n G ok ⟨U,z,hz,hm⟩
  exact hm (ok U z hz)

end RandomKripke
