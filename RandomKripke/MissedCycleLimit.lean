import RandomKripke.CycleUnion
import RandomKripke.CountableImages

/-! Uniform bound for disjoint nonempty cycles of missed sets in the
fair directed frame. No analytic approximation or external library. -/

namespace RandomKripke

theorem prod_perm_nat {l r : List Nat} (h : l.Perm r) : l.prod = r.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap x y l => simp only [List.prod_cons]; ac_rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem prod_pair_nat {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun x => f x*g x)).prod = (l.map f).prod*(l.map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

variable {m n : Nat}

theorem next_prod (hm : 0 < m) (f : Fin m → Nat) :
    ((List.finRange m).map (fun i => f (nextIndex i))).prod =
      ((List.finRange m).map f).prod := by
  have nd : ((List.finRange m).map nextIndex).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    exact fun {i j} ne he => ne ((cycle_next_inj i j).mp he)
  have perm : ((List.finRange m).map nextIndex).Perm (List.finRange m) := by
    rw [List.perm_ext_iff_of_nodup nd (List.nodup_finRange m)]
    intro i
    obtain ⟨j,hj⟩ := cycle_next_onto hm (nextIndex (m := m)) (fun _ => rfl) i
    exact ⟨fun _ => List.mem_finRange _,fun _ =>
      List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩⟩
  have h := prod_perm_nat (perm.map f)
  rw [List.map_map] at h
  exact h

structure DisjointFibres (S : Fin m → VertexSet n) : Prop where
  nd : ∀ i, (S i).Nodup
  positive : ∀ i, 0 < (S i).length
  disjoint : ∀ i j, i ≠ j → ∀ y ∈ S i, y ∉ S j

def equationsOn (S : Fin m → VertexSet n) (l : List (Fin m)) (w : FairWord n) :=
  ∀ i ∈ l, columnEvent (S (nextIndex i)) (S i) w

def cycleWitness (S : Fin m → VertexSet n) (w : FairWord n) :=
  DisjointFibres S ∧ equationsOn S (List.finRange m) w

theorem exact_cycle_step (S : Fin m → VertexSet n) (hs : DisjointFibres S)
    (i : Fin m) (l : List (Fin m)) (hi : i ∉ l) :
    wordCount n * eventCount (equationsOn S (i::l)) =
      transitionWords n (S (nextIndex i)).length (S i).length * eventCount (equationsOn S l) := by
  have fresh (x : Fin n) : untouched (equationsOn S l) x (S (nextIndex i)) := by
    intro y hy w
    unfold equationsOn
    apply forall_congr'
    intro j
    by_cases hj : j ∈ l
    · have ne : nextIndex i ≠ nextIndex j :=
        fun h => hi (((cycle_next_inj i j).mp h).symm ▸ hj)
      rw [column_stable (hs.disjoint _ _ ne y hy)]
    · simp [hj]
  have he : equationsOn S (i::l) = fun w =>
      equationsOn S l w ∧ columnEvent (S (nextIndex i)) (S i) w := by
    funext w
    simp [equationsOn,and_comm]
  rw [he]
  exact column_count _ _ _ (hs.nd _) (hs.nd _) fresh

theorem cycle_list_bound (S : Fin m → VertexSet n) (hs : DisjointFibres S)
    (t D : Nat) (hd : 1 ≤ D) (ht : 4*D*D+2*D ≤ t) (tn : t ≤ n)
    (lo : t*2^t ≤ n) (hi : n < (t+1)*2^(t+1)) (l : List (Fin m)) (hl : l.Nodup) :
    (D*2^n*wordCount n)^l.length * eventCount (equationsOn S l) ≤
      wordCount n * (l.map (fun i =>
        departureBound n t (S (nextIndex i)).length * arrivalBound n t (S i).length)).prod := by
  induction l with
  | nil =>
    rw [event_all (by simp [equationsOn])]
    simp
  | cons i l ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
    have he := transition_bound n _ _ t D (hs.positive (nextIndex i)) (hs.positive i)
        (vertices_le _ (hs.nd _)) (vertices_le _ (hs.nd _)) hd ht lo hi tn
    have hh := Nat.mul_le_mul he (ih hn)
    rw [List.length_cons,Nat.pow_succ,List.map_cons,List.prod_cons,
      Nat.mul_assoc _ (D*2^n*wordCount n),Nat.mul_assoc (D*2^n) (wordCount n),
      exact_cycle_step S hs i l h]
    apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))
    exact Nat.le_of_eq (by ac_rfl)

theorem witness_bound (hm : 0 < m) (S : Fin m → VertexSet n)
    (t D : Nat) (hd : 1 ≤ D) (ht : 4*D*D+2*D ≤ t) (tn : t ≤ n)
    (lo : t*2^t ≤ n) (hi : n < (t+1)*2^(t+1)) :
    (D*2^n*wordCount n)^m * eventCount (cycleWitness S) ≤
      wordCount n * ((List.finRange m).map (fun i => fibreCost n t (S i).length)).prod := by
  by_cases hs : DisjointFibres S
  · have h := cycle_list_bound S hs t D hd ht tn lo hi _ (List.nodup_finRange m)
    rw [List.length_finRange,prod_pair_nat (fun i => departureBound n t (S (nextIndex i)).length)
      (fun i => arrivalBound n t (S i).length),
      next_prod hm (fun i => departureBound n t (S i).length),
      ← prod_pair_nat] at h
    apply Nat.le_trans _ h
    exact Nat.mul_le_mul_left _ (event_mono (fun _ hw => hw.2))
  · rw [event_none (by simp [cycleWitness,hs]),Nat.mul_zero]
    exact Nat.zero_le _

theorem missed_to_witness {w : FairWord n} (h : missedCycle (fairRows n w) m) :
    ∃ S : Fin m → VertexSet n, (∀ i ∈ List.finRange m, S i ∈ subLists (List.finRange n)) ∧
      cycleWitness S w := by
  classical
  obtain ⟨A,inh,dis,eqs⟩ := h
  let S := fun i => (List.finRange n).filter (fun x => decide (A i x))
  have mem (i : Fin m) (x : Fin n) : x ∈ S i ↔ A i x := by simp [S,List.mem_finRange]
  refine ⟨S,fun _ _ => filtered_choice _ _,⟨?_,?_,?_⟩,?_⟩
  · exact fun i => List.Pairwise.filter _ (List.nodup_finRange n)
  · intro i
    obtain ⟨x,hx⟩ := inh i
    exact List.length_pos_of_mem ((mem i x).mpr hx)
  · exact fun i j ne x hx hy => dis i j ne x ⟨(mem i x).mp hx,(mem j x).mp hy⟩
  · intro i _ x
    rw [mem,eqs]
    simp [missesRow,mem]
    grind

/-- Uniform in m, including m=1. For T=4D²+2D, all n ≥ T*2^T
have failure fraction at most (192/D)^m. -/
theorem missed_cycle_count (n m D : Nat) (hm : 0 < m) (hd : 1 ≤ D)
    (hn : (4*D*D+2*D)*2^(4*D*D+2*D) ≤ n) :
    D^m * eventCount (fun w => missedCycle (fairRows n w) m) ≤
      192^m * wordCount n := by
  obtain ⟨t,ht,tn,lo,hi⟩ := scale_exists _ _ hn
  let cost := fun s : VertexSet n => fibreCost n t s.length
  have h := assignment_count (List.finRange m) (List.nodup_finRange _)
    (subLists (List.finRange n)) ((D*2^n*wordCount n)^m) (wordCount n) cost cycleWitness
    (by
      intro f g hfg
      rw [show f = g from funext (fun i => hfg i (List.mem_finRange _))]
      exact fun _ hw => hw)
    (fun f => witness_bound hm f t D hd ht tn lo hi)
  rw [List.length_finRange] at h
  have sum := fibre_sum n t tn (by omega)
  have h₁ := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sum m))
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left _ (event_mono
    (fun w (hw : missedCycle (fairRows n w) m) => missed_to_witness hw))) h₁
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow 192] at h₂
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.pow_pos (n := m) (Nat.two_pow_pos n))
      (Nat.pow_pos (n := m) (Nat.two_pow_pos (n*n))))
  apply Nat.le_trans _ (Nat.le_trans h₂ (Nat.le_of_eq (by unfold wordCount; ac_rfl)))
  exact Nat.le_of_eq (by unfold wordCount; ac_rfl)

theorem cycle_length_le {R : Fin n → Fin n → Prop} (h : missedCycle R m) : m ≤ n := by
  obtain ⟨A,inh,dis,_⟩ := h
  let f := fun i => Classical.choose (inh i)
  have hf (i) : A i (f i) := Classical.choose_spec (inh i)
  have nd : ((List.finRange m).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange m)
    intro i j ne he
    exact dis i j ne (f i) ⟨hf i,he.symm ▸ hf j⟩
  have hlen := vertices_le _ nd
  rwa [List.length_map,List.length_finRange] at hlen

def shortCycle (r : Nat) (w : FairWord n) :=
  ∃ m, 0 < m ∧ m ≤ r ∧ missedCycle (fairRows n w) m

theorem cycle_geometric (n k r : Nat)
    (h : ∀ m, 0 < m → (k+1)^m * eventCount (fun w => missedCycle (fairRows n w) m) ≤
      wordCount n) :
    (k+1)^r * (k * eventCount (fun w : FairWord n => shortCycle r w)) + wordCount n ≤
      (k+1)^r * wordCount n := by
  induction r with
  | zero =>
    have h0 : ∀ w : FairWord n, ¬ shortCycle 0 w := by
      rintro _ ⟨m,hp,he,_⟩
      omega
    rw [event_none h0]
    simp
  | succ r ih =>
    let A := fun w : FairWord n => shortCycle r w
    let B := fun w => missedCycle (fairRows n w) (r+1)
    have he : ∀ w : FairWord n, shortCycle (r+1) w → A w ∨ B w := by
      rintro w ⟨m,hp,hl,hw⟩
      by_cases hm : m = r+1
      · subst m; exact Or.inr hw
      · exact Or.inl ⟨m,hp,by omega,hw⟩
    have hu := Nat.le_trans (event_mono he) (event_union A B)
    have hh := Nat.mul_le_mul_left (k+1) ih
    have hb := Nat.mul_le_mul_left k (h (r+1) (Nat.succ_pos _))
    change k*((k+1)^(r+1)*eventCount B) ≤ _ at hb
    calc
      _ ≤ (k+1)^(r+1)*(k*(eventCount A+eventCount B)) + wordCount n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)) (Nat.le_refl _)
      _ = (k+1)^(r+1)*(k*eventCount A) +
          k*((k+1)^(r+1)*eventCount B) + wordCount n := by
        rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ k (eventCount B)]
      _ ≤ (k+1)*((k+1)^r*(k*eventCount A)+wordCount n) := by
        rw [Nat.mul_add (k+1) _ (wordCount n),← Nat.mul_assoc (k+1) ((k+1)^r),
          ← Nat.pow_succ',Nat.succ_mul k (wordCount n),show r.succ = r+1 from rfl]
        omega
      _ ≤ _ := by rw [Nat.pow_succ',Nat.mul_assoc]; exact hh

def noMissedCycles : LabelledEvent :=
  fun _ R => ∀ m, 0 < m → ¬ missedCycle R m

/-- A single event excludes all lengths, including lengths depending on n. -/
theorem fair_no_missed_cycles : fairLimit noMissedCycles := by
  intro k _
  let D := 192*(k+1)
  let T := 4*D*D+2*D
  refine ⟨T*2^T,?_⟩
  intro n hn
  have h (m : Nat) (hm : 0 < m) :
      (k+1)^m * eventCount (fun w => missedCycle (fairRows n w) m) ≤ wordCount n := by
    have hc := missed_cycle_count n m D hm (by unfold D; omega) hn
    unfold D at hc
    rw [Nat.mul_pow,Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_left hc (Nat.pow_pos (by decide))
  have hsum := cycle_geometric n k n h
  have hfail : fairFailures noMissedCycles n ≤
      eventCount (fun w : FairWord n => shortCycle n w) := by
    apply bad_count_mono
    intro w hw m hm he
    exact hw ⟨m,hm,cycle_length_le he,he⟩
  have hp : 0 < wordCount n := Nat.two_pow_pos _
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hfail)
  apply Nat.lt_of_mul_lt_mul_left (a := (k+1)^n)
  change _ < (k+1)^n * wordCount n
  omega

theorem fair_missed_cycle (m : Nat) (hm : 0 < m) :
    fairLimit (fun _ R => ¬ missedCycle R m) :=
  fairTypical.mono (P := noMissedCycles) (Q := fun _ R => ¬ missedCycle R m)
    fair_no_missed_cycles (fun _ _ h => h m hm)

/-- A single high-probability event validates the whole one-letter family
in both languages, even when the length is chosen after seeing the sample. -/
theorem fair_cycle_family :
    fairLimit (fun _ R => ∀ m, 0 < m → ∀ useU, valid R (cycleSeparator useU m)) := by
  apply fairTypical.mono
    (P := fun _ R => twoSteps R ∧ ∀ m, 0 < m → ¬ missedCycle R m)
    (Q := fun _ R => ∀ m, 0 < m → ∀ useU, valid R (cycleSeparator useU m))
    (fairTypical.meet (P := fun _ R => twoSteps R) (Q := noMissedCycles)
      fair_two_steps fair_no_missed_cycles)
  exact fun _ R h m hm u => cycle_separator_valid R u m (fun _ => h.1) (h.2 m hm)

theorem fair_no_cycle_images :
    fairLimit (fun _ R => ∀ m, 0 < m → ¬ ∃ f, mapsOnto R (cycle m) f) := by
  apply fairTypical.mono
    (P := fun _ R => ∀ m, 0 < m → ∀ useU, valid R (cycleSeparator useU m))
    (Q := fun _ R => ∀ m, 0 < m → ¬ ∃ f, mapsOnto R (cycle m) f)
    fair_cycle_family
  rintro _ R h m hm ⟨f,hf⟩
  exact cycle_separator_fails false m (image_valid hf (h m hm false))

/-- Only the repaired-path input of the separation argument remains. -/
theorem fair_gap_from_repairs {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (hp : ∀ m, 2 ≤ m → ∀ i : Fin m,
        fairLimit (fun _ R => ∃ f, mapsOnto R (fill (cycle m) (some i)) f))
    (useU : Bool) (Γ : List Formula)
    (hs : ∀ a ∈ Γ, fairLimit (fun _ R => valid R a)) :
    ∃ m, 2 ≤ m ∧ usesOnlyZero useU (cycleSeparator useU m) ∧
      fairLimit (fun _ R => valid R (cycleSeparator useU m)) ∧
      ¬ Derives (fun b => valid B b ∨ b ∈ Γ) (cycleSeparator useU m) :=
  fair_gap_from_cycles ext (fun m hm => fair_missed_cycle m (by omega)) hp useU Γ hs

end RandomKripke
