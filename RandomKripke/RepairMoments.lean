import RandomKripke.MissedCycleLogics

/-! A finite second-moment criterion for the last input to separation.
A constant probability on arbitrarily large samples suffices. -/

namespace RandomKripke

section Sum
variable {α β : Type}

def tally (l : List α) (f : α → Nat) := (l.map f).sum

theorem tally_cons (l : List α) (x : α) (f : α → Nat) :
    tally (x::l) f = f x + tally l f := rfl

theorem tally_const (l : List α) (c : Nat) :
    tally l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp [tally]
  | cons x l ih => rw [tally_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem tally_add (l : List α) (f g : α → Nat) :
    tally l (fun i => f i + g i) = tally l f + tally l g := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [tally_cons,ih,tally_cons,tally_cons]; omega

theorem tally_mul (l : List α) (c : Nat) (f : α → Nat) :
    tally l (fun x => c*f x) = c*tally l f := by
  induction l with
  | nil => simp [tally]
  | cons _ _ ih => rw [tally_cons,ih,tally_cons,Nat.mul_add]

theorem tally_mono (l : List α) {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    tally l f ≤ tally l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [tally_cons,tally_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem tally_swap (l : List α) (s : List β) (f : α → β → Nat) :
    tally l (fun x => tally s (f x)) = tally s (fun y => tally l (fun x => f x y)) := by
  induction l with
  | nil => change 0 = tally s (fun _ => 0); rw [tally_const,Nat.mul_zero]
  | cons x l ih =>
    simp only [tally_cons,tally_add,ih]

theorem tally_square (l : List α) (f : α → Nat) :
    (tally l f)^2 = tally l (fun i => tally l (fun j => f i * f j)) := by
  simp only [tally_mul]
  rw [Nat.pow_two,← tally_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact Nat.mul_comm _ _

open Classical in
noncomputable def mark (p : Prop) := if p then 1 else 0

theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [mark,hp,hq]

theorem mark_count (p : α → Prop) (l : List α) :
    tally l (fun x => mark (p x)) = badCount (fun x => ¬ p x) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [tally_cons,ih,badCount]
    by_cases hx : p x <;> simp only [mark,hx,not_true,not_false_eq_true,↓reduceIte]

end Sum

variable {n : Nat} {α : Type}

theorem sum_words (p : FairWord n → Prop) :
    tally (List.finRange (wordCount n)) (fun w => mark (p w)) = eventCount p :=
  mark_count _ _

noncomputable def witnessesAt (l : List α) (E : α → FairWord n → Prop) (w : FairWord n) :=
  tally l (fun i => mark (E i w))

theorem witness_first (l : List α) (E : α → FairWord n → Prop) :
    tally (List.finRange (wordCount n)) (witnessesAt l E) =
      tally l (fun i => eventCount (E i)) := by
  unfold witnessesAt
  rw [tally_swap _ _ (fun w i => mark (E i w))]
  simp only [sum_words]

theorem witness_second (l : List α) (E : α → FairWord n → Prop) :
    tally (List.finRange (wordCount n)) (fun w => (witnessesAt l E w)^2) =
      tally l (fun i => tally l (fun j => eventCount (fun w => E i w ∧ E j w))) := by
  unfold witnessesAt
  simp only [tally_square,← mark_and]
  let f := fun (w : FairWord n) i j => mark (E i w ∧ E j w)
  rw [tally_swap _ _ (fun w i => tally l (f w i))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [tally_swap _ _ (fun w j => f w i j)]
  simp only [f,sum_words]

theorem variable_square (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 2*a*(a+x)+x^2 = a^2+(a+x)^2 := by grind
    omega
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 2*(b+x)*b+x^2 = (b+x)^2+b^2 := by grind
    omega

theorem witness_penalty (l : List α) (E : α → FairWord n → Prop)
    (target : FairWord n → Prop) (good : ∀ i ∈ l, ∀ w, E i w → target w)
    (D : Nat) (w : FairWord n) :
    4*l.length*D*witnessesAt l E w ≤
      D^2*(witnessesAt l E w)^2 + 4*l.length^2*mark (target w) := by
  by_cases ht : target w
  · have h := variable_square (D*witnessesAt l E w) (2*l.length)
    rw [Nat.mul_pow,Nat.mul_pow] at h
    rw [show mark (target w) = 1 by simp [mark,ht],Nat.mul_one]
    apply Nat.le_trans _ h
    exact Nat.le_of_eq (by rw [show 4 = 2*2 by decide]; ac_rfl)
  · have he : witnessesAt l E w ≤ tally l (fun _ => 0) := by
      apply tally_mono
      intro i hi
      have hh : ¬ E i w := fun h => ht (good i hi w h)
      simp [mark,hh]
    rw [tally_const,Nat.mul_zero] at he
    rw [Nat.eq_zero_of_le_zero he,Nat.mul_zero]
    exact Nat.zero_le _

/-- The first moment is for completed candidates. The second moment
may be bounded using the larger partial events, including the diagonal. -/
theorem quarter_from_moments (l : List α) (hl : 0 < l.length) (D : Nat)
    (partialEvent complete : α → FairWord n → Prop) (target : FairWord n → Prop)
    (sub : ∀ i ∈ l, ∀ w, complete i w → partialEvent i w)
    (good : ∀ i ∈ l, ∀ w, complete i w → target w)
    (first : ∀ i ∈ l, 3 * wordCount n ≤ 4*D * eventCount (complete i))
    (second : ∀ i ∈ l, D^2 * tally l (fun j =>
        eventCount (fun w => partialEvent i w ∧ partialEvent j w)) ≤ 2*l.length*wordCount n) :
    wordCount n ≤ 4 * eventCount target := by
  have bound := tally_mono (List.finRange (wordCount n))
    (fun w _ => witness_penalty l complete target good D w)
  rw [tally_add,tally_mul,tally_mul,tally_mul,witness_first,witness_second,sum_words] at bound
  have low := tally_mono l first
  rw [tally_const,tally_mul] at low
  have high (i : α) (hi : i ∈ l) :
      D^2*tally l (fun j => eventCount (fun w => complete i w ∧ complete j w)) ≤
        2*l.length*wordCount n := by
    apply Nat.le_trans _ (second i hi)
    apply Nat.mul_le_mul_left
    apply tally_mono
    intro j hj
    exact event_mono (fun w h => ⟨sub i hi w h.1,sub j hj w h.2⟩)
  have upper := tally_mono l high
  rw [tally_mul,tally_const] at upper
  have comb := Nat.le_trans bound (Nat.add_le_add upper (Nat.le_refl _))
  have big := Nat.mul_le_mul_left l.length low
  rw [← Nat.mul_assoc l.length (4*D),
    show l.length*(4*D) = 4*l.length*D by ac_rfl] at big
  have h := Nat.le_trans big comb
  rw [show l.length*(l.length*(3*wordCount n)) = 3*(l.length^2*wordCount n) by
        rw [Nat.pow_two]; ac_rfl,
      show l.length*(2*l.length*wordCount n) = 2*(l.length^2*wordCount n) by
        rw [Nat.pow_two]; ac_rfl,
      show 4*l.length^2*eventCount target = l.length^2*(4*eventCount target) by ac_rfl] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hl)
  omega

def repairEvent (m : Nat) (i : Fin m) (w : FairWord n) :=
  ∃ f, mapsOnto (fairRows n w) (fill (cycle m) (some i)) f

/-- Only infinitely many sample sizes are required, with a fixed positive
probability. The sample size may depend on which edge is repaired. -/
def repairFrequently (m : Nat) (i : Fin m) :=
  ∀ N : Nat, ∃ n ≥ N, wordCount n ≤ 4 * eventCount (n := n) (repairEvent m i)

theorem frequent_repair_valid {m : Nat} {i : Fin m} (h : repairFrequently m i)
    {a : Formula} (hv : fairLimit (fun _ R => valid R a)) :
    valid (fill (cycle m) (some i)) a := by
  obtain ⟨N,hN⟩ := hv 4 (by decide)
  obtain ⟨n,hn,he⟩ := h N
  apply Classical.byContradiction
  intro hbad
  have le : eventCount (n := n) (repairEvent m i) ≤
      fairFailures (fun _ R => valid R a) n := by
    apply bad_count_mono
    rintro w hw ⟨f,hf⟩
    exact hbad (image_valid hf hw)
  exact Nat.not_lt.mpr (Nat.le_trans he (Nat.mul_le_mul_left 4 le)) (hN n hn)

theorem gap_from_frequent_repairs {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m, repairFrequently m i)
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) := by
  let m := budget Γ + 2
  have hm : 2 ≤ m := by unfold m; omega
  refine ⟨m,hm,cycle_separator_one_letter useU m,?_,?_⟩
  · exact fairTypical.mono
      (P := fun _ R => ∀ j, 0 < j → ∀ u, valid R (cycleSeparator u j))
      (Q := fun _ R => valid R (cycleSeparator useU m))
      fair_cycle_family (fun _ _ h => h m (by omega) useU)
  · have hv : ∀ a, valid B a ∨ a ∈ Γ → valid (cycle m) a := by
      rintro a (hb | ha)
      · obtain ⟨f,hf⟩ := extension_cycle_image ext m
        exact image_valid hf hb
      · apply cycle_transfer m a (Nat.lt_of_le_of_lt (within Γ a ha) (by unfold m; omega))
        exact fun i => frequent_repair_valid (hp m hm i) (hs a ha)
    exact fun hd => cycle_separator_fails useU m (sound hv hd)

end RandomKripke
