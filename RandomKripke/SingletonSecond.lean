import RandomKripke.SingletonSizes

/-! Second moment of the number of placements with a missing singleton. -/
namespace RandomKripke

variable {n k m : Nat}

noncomputable def jointMarks (a : TracePlacement n) (t : VertexSet n) :=
  tally t (fun y => eventCount (traceJoint a (t,y)))

theorem mark_sum_le {α : Type} (l : List α) (x : α) (hl : l.Nodup) :
    tally l (fun y => mark (x = y)) ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hl
    rw [tally_cons]
    by_cases h : x = z
    · subst z
      have b : tally l (fun y => mark (x = y)) ≤ tally l (fun _ => 0) :=
        tally_mono _ (fun y hy => by simp [mark,show x ≠ y from fun e => hz (e.symm ▸ hy)])
      rw [tally_const,Nat.mul_zero] at b
      rw [show tally l (fun y => mark (x = y)) = 0 by omega]; simp [mark]
    simpa [mark,h] using ih nd

theorem mark_diagonal {a : TracePlacement n} (h : TraceScale n k m)
    (ha : a ∈ tracePlacements n k) (t : VertexSet n) (ht : t ∈ traceSubsets (List.finRange n) k)
    (hd : (traceDiff t a.1).length = 0) :
    jointMarks a t ≤ 2 * transitionWords n k k := by
  obtain ⟨nd,len,hx⟩ := trace_placement_mem ha
  obtain ⟨sub,lt⟩ := trace_subset_mem ht
  have nt := sub.nodup (List.nodup_finRange n)
  have eq : t = a.1 := by
    have empty := List.length_eq_zero_iff.mp hd
    have u : traceShared t a.1 = t := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (Classical.byContradiction (fun no => by
        have := (trace_diff_mem t a.1 x).mpr ⟨hx,no⟩
        simp [empty] at this))
    have b := sub.filter (fun u => decide (u ∈ a.1))
    change (traceShared t a.1).Sublist _ at b
    rw [u] at b
    have v := b.eq_of_length (by rw [matched_length _ nd,len,lt])
    obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    have b' := (trace_subset_mem hs).1.filter (fun u => decide (u ∈ s))
    rw [List.filter_eq_self.mpr (by exact fun y hy => decide_eq_true hy)] at b'
    exact v.trans (b'.eq_of_length (matched_length s nd).symm).symm
  subst t
  let Y := transitionWords n k k
  let Z := traceWords n k
  have per (y : Fin n) (_ : y ∈ a.1) :
      eventCount (traceJoint a (a.1,y)) ≤ Z + Y*mark (a.2 = y) := by
    by_cases e : a.2 = y
    · have b := event_mono (fun w (hw : traceJoint a (a.1,y) w) => hw.1)
      rw [trace_success_count ha] at b
      simp only [mark,e,↓reduceIte,Nat.mul_one]
      exact Nat.le_trans b (Nat.le_add_left _ _)
    simp only [mark,e,↓reduceIte,Nat.mul_zero,Nat.add_zero]
    unfold Z
    rw [← len,← trace_pair_count a.1 a.2 y nd hx e]
    apply event_mono
    rintro w ⟨p,q⟩ z hz
    have u := p z hz
    have v := q z hz
    by_cases g : z ∈ a.1 <;> simp [traceRow,g] at u v ⊢ <;> grind
  have b := tally_mono a.1 per
  rw [tally_add,tally_const,len,tally_mul] at b
  have d : k*Z ≤ Y := by
    let r := 2^k-2
    have hp := (trace_room_full h)
    have u : r+1 = 2^k-1 := by unfold r; omega
    have g := geometric_linear r (n-k)
    have f : n-k = k*(r+1) := by rw [u,Nat.mul_sub,Nat.mul_one,← h.size]
    have t := Nat.le_trans (Nat.mul_le_mul_right (r^(n-k))
      (show (r+1)*k ≤ n-k+1 by rw [Nat.mul_comm]; omega)) g
    rw [Nat.mul_assoc] at t
    have e := Nat.le_of_mul_le_mul_left t (Nat.succ_pos _)
    rw [u] at e
    unfold Z Y traceWords transitionWords
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ e
  apply Nat.le_trans b
  rw [Nat.two_mul]
  exact Nat.add_le_add d (Nat.le_trans (Nat.mul_le_mul_left Y (mark_sum_le _ _ nd))
    (Nat.le_of_eq (Nat.mul_one _)))

noncomputable def jointClass (a : TracePlacement n) (j d : Nat) :=
  tally (overlapClass (List.finRange n) a.1 j d) (jointMarks a)

theorem joint_class_estimate {a : TracePlacement n} (ha : a ∈ tracePlacements n k)
    (j d : Nat) (e : j+d = k) (D C : Nat)
    (bound : ∀ b ∈ tracePlacements n k, (traceDiff b.1 a.1).length = d →
      D * eventCount (traceJoint a b) ≤ C) :
    D * jointClass a j d ≤ overlapCount n k j d * (k*C) := by
  obtain ⟨hs,len,_⟩ := trace_placement_mem ha
  let l := overlapClass (List.finRange n) a.1 j d
  have sz : l.length = overlapCount n k j d := by rw [class_size _ hs,len]
  rw [← sz,← tally_const]
  unfold jointClass
  rw [← tally_mul]
  apply tally_mono
  intro t ht
  obtain ⟨mem,h⟩ := List.mem_filter.mp ht
  rw [e] at mem
  have tl := (trace_subset_mem mem).2
  rw [← tl,← tally_const,jointMarks,← tally_mul]
  apply tally_mono
  intro y hy
  exact bound (t,y) (List.mem_flatMap.mpr ⟨t,mem,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)
    (of_decide_eq_true h).2

def jointBudget (n k : Nat) := subChoices n k * k * (transitionWords n k k)^2

theorem budget_lower (h : TraceScale n k m) :
    wordCount n * transitionWords n k k ≤ 4 * jointBudget n k := by
  have b := trace_first_lower n k h.pos h.size
  rw [trace_first_exact] at b
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  exact Nat.le_of_eq (by unfold jointBudget; rw [Nat.pow_two]; ac_rfl)

theorem joint_far_class {a : TracePlacement n} (h : TraceScale n k m)
    (ha : a ∈ tracePlacements n k) (j d : Nat) (e : j+d = k) (hj : j ≤ m) :
    (if j = 0 then 1 else k) * (wordCount n * jointClass a j d) ≤ 4 * jointBudget n k := by
  have even := h.even
  have many := (trace_many h)
  have b := joint_class_estimate ha j d e (wordCount n)
    (4*(2^j)^j*(transitionWords n k k)^2) (fun _ hb hd =>
      joint_far ha hb hd e (show k+d+(n-(k+d)) = n by omega) h.size (trace_room_full h)
        (Nat.le_trans (trace_room_linear h) (Nat.pow_le_pow_right (by decide) (by omega))))
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  have f := Nat.mul_le_mul_right (4*k*(transitionWords n k k)^2) (trace_far_size h j d e hj)
  unfold jointBudget
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans f (Nat.le_of_eq (by ac_rfl)))

theorem joint_near_class {a : TracePlacement n} (h : TraceScale n k m)
    (ha : a ∈ tracePlacements n k) (j d : Nat) (e : j+d = k) (hj : m ≤ j) (hd : d ≠ 0) :
    k * (wordCount n * jointClass a j d) ≤ 4 * jointBudget n k := by
  have many := (trace_many h)
  have hp := (trace_room_full h)
  let D := (2^j*(2^k-1))^d
  have b := joint_class_estimate ha j d e D (transitionWords n k k)
    (fun _ hb hd => joint_near ha hb hd e (show k+d+(n-(k+d)) = n by omega) (by omega))
  have dp : 0 < D := Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos j) (by omega))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans _ (budget_lower h)
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ dp
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (trace_near_size h j d e hj hd))
  exact Nat.le_of_eq (by ac_rfl)

theorem joint_all_classes {a : TracePlacement n} (h : TraceScale n k m)
    (ha : a ∈ tracePlacements n k) :
    wordCount n * tally (tracePlacements n k) (fun b => eventCount (traceJoint a b)) ≤
      16 * jointBudget n k := by
  have hk := h.pos
  let G := fun j => wordCount n * jointClass a j (k-j)
  let M := jointBudget n k
  have zero : G 0 ≤ 4*M := by
    simpa [G,M] using joint_far_class h ha 0 k (by omega) (by omega)
  have middle (j : Nat) (lo : 0 < j) (hi : j < k) : k*G j ≤ 4*M := by
    by_cases hj : j ≤ m
    · simpa only [ite_eq_right (by omega : j ≠ 0)] using
        joint_far_class h ha j (k-j) (by omega) hj
    exact joint_near_class h ha j (k-j) (by omega) (by omega) (by omega)
  have last : G k ≤ 8*M := by
    have ht : jointClass a k 0 ≤ 2 * transitionWords n k k := by
      obtain ⟨hs,len,_⟩ := trace_placement_mem ha
      let l := overlapClass (List.finRange n) a.1 k 0
      have b : tally l (jointMarks a) ≤ tally l (fun _ => 2*transitionWords n k k) := by
        apply tally_mono
        intro t ht
        obtain ⟨mem,u⟩ := List.mem_filter.mp ht
        exact mark_diagonal h ha t mem (of_decide_eq_true u).2
      unfold l at b
      rw [tally_const,class_size _ hs,len,overlapCount,choices_diag,choices_zero,
        Nat.one_mul] at b
      exact b
    unfold G
    rw [Nat.sub_self]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
    rw [Nat.mul_left_comm]
    have := budget_lower h
    unfold M
    omega
  have b (t : Nat) (ht : t ≤ k) :
      k*prefixSum G t ≤ k*(4*M)+t*(4*M) := by
    induction t with
    | zero => simp [prefixSum]
    | succ t ih =>
      rw [prefixSum,Nat.mul_add,Nat.succ_mul t,← Nat.add_assoc]
      by_cases z : t = 0
      · subst t
        simp only [prefixSum,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
        exact Nat.le_trans (Nat.mul_le_mul_left _ zero) (Nat.le_add_right _ _)
      exact Nat.add_le_add (ih (by omega)) (middle t (by omega) ht)
  have p : prefixSum G k ≤ 8*M := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [show 8*M = 4*M+4*M by omega,Nat.mul_add]
    exact b k (Nat.le_refl _)
  rw [tracePlacements,tally_flat]
  simp only [tally_map]
  change wordCount n * tally (traceSubsets (List.finRange n) k) (jointMarks a) ≤ _
  rw [class_tally k a.1,← prefix_scale]
  change prefixSum G (k+1) ≤ 16*M
  rw [prefixSum]
  omega

end RandomKripke
