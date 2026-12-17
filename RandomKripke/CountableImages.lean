import RandomKripke.FairTwoSteps

/-! Every enumerated finite or countable target with a two-way centre is a surjective
bounded-morphic image of any relation on Nat realizing the one-point
extension property. This construction is independent of the probability
estimates. -/

namespace RandomKripke

/-- The usual extension property restricted to finite initial segments.
Incoming and outgoing bits and the new loop bit can be prescribed. -/
def realizesExtensions (B : Nat → Nat → Prop) :=
  ∀ (n : Nat) (incoming outgoing : Nat → Prop) (loop : Prop),
    ∃ z, n ≤ z ∧ (B z z ↔ loop) ∧
      ∀ x, x < n → (B x z ↔ incoming x) ∧ (B z x ↔ outgoing x)

/-- The only instances of the extension property needed here. -/
def isolatedTargets (B : Nat → Nat → Prop) :=
  ∀ (n s : Nat), s < n →
    ∃ z, n ≤ z ∧ ¬ B z z ∧ B s z ∧
      ∀ x, x < n → (B x z → x = s) ∧ ¬ B z x

theorem extension_isolated {B : Nat → Nat → Prop} (h : realizesExtensions B) :
    isolatedTargets B := by
  intro n s hs
  obtain ⟨z,hz,loop,edge⟩ := h n (fun x => x = s) (fun _ => False) False
  exact ⟨z,hz,loop.mp,(edge s hs).1.mpr rfl,fun x hx =>
    ⟨(edge x hx).1.mp,(edge x hx).2.mp⟩⟩

/-- A finite target presented by a list of labels indexed from zero.
The enumeration may contain repetitions. -/
structure CentralTable {Y : Type} (R : Y → Y → Prop) where
  centre : Y
  send : ∀ y, R centre y
  receive : ∀ y, R y centre
  size : Nat
  positive : 0 < size
  label : Nat → Y
  covers : ∀ y, ∃ i, i < size ∧ label i = y

/-- Schedule each source-label request at a time when the source is ready. -/
structure ImageSchedule {Y : Type} (R : Y → Y → Prop) where
  centre : Y
  send : ∀ y, R centre y
  receive : ∀ y, R y centre
  source : Nat → Nat
  label : Nat → Y
  ready : ∀ t, source t ≤ t
  covers : ∀ x y, ∃ t, source t = x ∧ label t = y

def CentralTable.schedule {Y : Type} {R : Y → Y → Prop} (D : CentralTable R) :
    ImageSchedule R where
  centre := D.centre
  send := D.send
  receive := D.receive
  source t := t / D.size
  label t := D.label (t % D.size)
  ready t := Nat.div_le_self t D.size
  covers x y := by
    obtain ⟨i,hi,rfl⟩ := D.covers y
    refine ⟨D.size*x+i,?_,?_⟩
    · rw [Nat.mul_add_div D.positive, Nat.div_eq_of_lt hi, Nat.add_zero]
    · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

section Construction

variable {Y : Type} {B : Nat → Nat → Prop} {R : Y → Y → Prop}

/-- At time t all vertices strictly below bound have a permanent label.
The bound exceeds t, so every source scheduled at time t already exists. -/
structure ImageStage (B : Nat → Nat → Prop) (R : Y → Y → Prop) (t : Nat) where
  bound : Nat
  ready : t < bound
  val : Nat → Y
  safe : ∀ x y, x < bound → y < bound → B x y → R (val x) (val y)

def advances (D : ImageSchedule R) {t : Nat} (a : ImageStage B R t)
    (b : ImageStage B R (t+1)) :=
  a.bound ≤ b.bound ∧ (∀ x, x < a.bound → b.val x = a.val x) ∧
    (R (a.val (D.source t)) (D.label t) →
     ∃ y, y < b.bound ∧ B (D.source t) y ∧ b.val y = D.label t)

/-- Take one fresh witness. All skipped vertices get the centre label, so
their arbitrary incident arrows create no forbidden pair. -/
theorem image_step (h : isolatedTargets B) (D : ImageSchedule R)
    {t : Nat} (a : ImageStage B R t) :
    ∃ b, advances D a b := by
  classical
  let s := D.source t
  let wanted := D.label t
  have hs : s < a.bound := Nat.lt_of_le_of_lt (D.ready t) a.ready
  obtain ⟨z,hz,noLoop,hit,isolate⟩ := h a.bound s hs
  let chosen := if R (a.val s) wanted then wanted else D.centre
  have legal : R (a.val s) chosen := by
    unfold chosen
    split
    · assumption
    · exact D.receive _
  let f := fun x => if x < a.bound then a.val x else if x = z then chosen else D.centre
  have old (x) (hx : x < a.bound) : f x = a.val x := by simp [f, hx]
  have fresh : f z = chosen := by simp [f, Nat.not_lt.mpr hz]
  have skipped (x) (hx : ¬ x < a.bound) (ne : x ≠ z) : f x = D.centre := by
    simp [f, hx, ne]
  have safe : ∀ x y, x < z+1 → y < z+1 → B x y → R (f x) (f y) := by
    intro x y _ _ he
    by_cases hx : x < a.bound
    · rw [old x hx]
      by_cases hy : y < a.bound
      · rw [old y hy]
        exact a.safe x y hx hy he
      · by_cases eq : y = z
        · subst y
          have ex := (isolate x hx).1 he
          rw [fresh, ex]
          exact legal
        · rw [skipped y hy eq]
          exact D.receive _
    · by_cases eq : x = z
      · subst x
        by_cases hy : y < a.bound
        · exact False.elim ((isolate y hy).2 he)
        · have ne : y ≠ z := by
            intro ey
            subst y
            exact noLoop he
          rw [skipped y hy ne]
          exact D.receive _
      · rw [skipped x hx eq]
        exact D.send _
  have rt := a.ready
  refine ⟨⟨z+1,by omega,f,safe⟩, Nat.le.step hz, old, ?_⟩
  intro hr
  refine ⟨z, Nat.lt_succ_self _, hit, ?_⟩
  change f z = wanted
  rw [fresh]
  have hw : R (a.val s) wanted := hr
  simp [chosen, hw]

noncomputable def imageStages (h : isolatedTargets B) (D : ImageSchedule R) :
    (t : Nat) → ImageStage B R t
  | 0 => ⟨1, by decide, fun _ => D.centre, fun _ _ _ _ _ => D.send _⟩
  | t+1 => Classical.choose (image_step h D (imageStages h D t))

theorem image_progress (h : isolatedTargets B) (D : ImageSchedule R) (t : Nat) :
    advances D (imageStages h D t) (imageStages h D (t+1)) := by
  rw [imageStages]
  exact Classical.choose_spec (image_step h D (imageStages h D t))

theorem image_stable (h : isolatedTargets B) (D : ImageSchedule R)
    (s t x : Nat) (hst : s ≤ t) (hx : x < (imageStages h D s).bound) :
    x < (imageStages h D t).bound ∧ (imageStages h D t).val x = (imageStages h D s).val x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction j with
  | zero => exact ⟨hx,rfl⟩
  | succ j ih =>
    obtain ⟨le,unchanged,_⟩ := image_progress h D (s+j)
    exact ⟨Nat.lt_of_lt_of_le ih.1 le, (unchanged x ih.1).trans ih.2⟩

noncomputable def imageLabel (h : isolatedTargets B) (D : ImageSchedule R) (x : Nat) :=
  (imageStages h D x).val x

theorem image_agrees (h : isolatedTargets B) (D : ImageSchedule R)
    (t x : Nat) (hx : x < (imageStages h D t).bound) :
    imageLabel h D x = (imageStages h D t).val x := by
  rcases Nat.le_total x t with le | le
  · exact (image_stable h D x t x le (imageStages h D x).ready).2.symm
  · exact (image_stable h D t x x le hx).2

theorem image_back (h : isolatedTargets B) (D : ImageSchedule R)
    (x : Nat) (v : Y) (he : R (imageLabel h D x) v) :
    ∃ y, B x y ∧ imageLabel h D y = v := by
  obtain ⟨t,source,target⟩ := D.covers x v
  have hx := Nat.lt_of_le_of_lt (D.ready t) (imageStages h D t).ready
  rw [source] at hx
  have step := (image_progress h D t).2.2
  rw [source, target, ← image_agrees h D t x hx] at step
  obtain ⟨y,hy,edge,val⟩ := step he
  exact ⟨y,edge,(image_agrees h D (t+1) y hy).trans val⟩

theorem image_forth (h : isolatedTargets B) (D : ImageSchedule R)
    (x y : Nat) (he : B x y) : R (imageLabel h D x) (imageLabel h D y) := by
  let t := max x y
  have hx := Nat.lt_of_le_of_lt (Nat.le_max_left x y) (imageStages h D t).ready
  have hy := Nat.lt_of_le_of_lt (Nat.le_max_right x y) (imageStages h D t).ready
  rw [image_agrees h D t x hx, image_agrees h D t y hy]
  exact (imageStages h D t).safe x y hx hy he

/-- A schedule can also enumerate the labels of an infinite target. -/
theorem scheduled_image (h : isolatedTargets B) (D : ImageSchedule R) :
    mapsOnto B R (imageLabel h D) := by
  constructor
  · intro v
    have h0 : imageLabel h D 0 = D.centre := by
      unfold imageLabel
      rw [imageStages]
    obtain ⟨y,_,hy⟩ := image_back h D 0 v (by rw [h0]; exact D.send _)
    exact ⟨y,hy⟩
  · intro x v
    constructor
    · exact image_back h D x v
    · rintro ⟨y,he,rfl⟩
      exact image_forth h D x y he

theorem central_table_image (h : isolatedTargets B) (D : CentralTable R) :
    mapsOnto B R (imageLabel h D.schedule) := scheduled_image h D.schedule

end Construction

def cycleTable (m : Nat) : CentralTable (cycle m) where
  centre := none
  send := fun _ => True.intro
  receive := by
    intro y
    cases y <;> simp [cycle]
  size := m+1
  positive := Nat.zero_lt_succ _
  label := fun i => if h : i < m then some ⟨i,h⟩ else none
  covers := by
    intro y
    cases y with
    | none => exact ⟨m, Nat.lt_succ_self _, by simp⟩
    | some i => exact ⟨i.val, by omega, by simp [i.isLt]⟩

theorem extension_cycle_image {B : Nat → Nat → Prop} (h : realizesExtensions B)
    (m : Nat) : ∃ f, mapsOnto B (cycle m) f :=
  ⟨_, central_table_image (extension_isolated h) (cycleTable m)⟩

/-- In the uniform labelled model only two probabilistic inputs remain.
The base frame is specified by the one-point extension property. -/
theorem fair_gap_from_cycles {B : Nat → Nat → Prop}
    (ext : realizesExtensions B)
    (hc : ∀ m, 2 ≤ m → fairLimit (fun _ R => ¬ missedCycle R m))
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m,
        fairLimit (fun _ R => ∃ f, mapsOnto R (fill (cycle m) (some i)) f))
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  fair_one_letter_gap B (fun m _ => extension_cycle_image ext m)
    fair_two_steps hc hp useU Γ hs

/-- Exact recovery of the chosen lengths over the logic of the base frame. -/
theorem extension_recovers_lengths {B : Nat → Nat → Prop}
    (ext : realizesExtensions B) (useU : Bool) (S : Nat → Prop)
    (m : Nat) (hm : 2 ≤ m) :
    cycleLogic (valid B) useU S (cycleSeparator useU m) ↔ S m := by
  apply cycle_logic_recovers _ _ _ _ m hm
  intro k _ b hb
  obtain ⟨f,hf⟩ := extension_cycle_image ext k
  exact image_valid hf hb

end RandomKripke
