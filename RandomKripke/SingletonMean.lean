import RandomKripke.SingletonInterpolation

/-! A mark and a set of k columns. At n = k * 2^k, the first moment is
k times the mass at the mode of a binomial of mean k. No Stirling estimate
is needed for an absolute lower bound. -/
namespace RandomKripke

theorem bin_mass (r n : Nat) :
    prefixSum (binWeight r n) (n+1) = (r+1)^n := by
  induction n with
  | zero => simp [prefixSum,bin_zero]
  | succ n ih =>
    rw [bin_total_step,prefixSum.eq_2 (binWeight r n) (n+1),
      bin_above _ (by omega : n < n+1),Nat.add_zero,ih,Nat.pow_succ]
    grind

theorem bin_peak (r n k : Nat) (hr : 0 < r) (hn : n = k*(r+1)) (i : Nat) :
    binWeight r n i ≤ binWeight r n k := by
  have b : n = k*r+k := by rw [hn,Nat.mul_add,Nat.mul_one]
  have up (j : Nat) (hj : j < k) : binWeight r n j ≤ binWeight r n (j+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < j+1 by omega) hr)
    rw [bin_adjacent]
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_right r (show j+1 ≤ k by omega)
    omega
  have down (j : Nat) (hj : k ≤ j) : binWeight r n (j+1) ≤ binWeight r n j := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < j+1 by omega) hr)
    rw [bin_adjacent]
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_right r (show k ≤ j+1 by omega)
    omega
  rcases Nat.le_total i k with h|h
  · suffices ∀ t, i+t ≤ k → binWeight r n i ≤ binWeight r n (i+t) by
      simpa [Nat.add_sub_of_le h] using this (k-i) (by omega)
    intro t
    induction t with
    | zero => exact fun _ => Nat.le_refl _
    | succ t ih => exact fun ht => Nat.le_trans (ih (by omega)) (up (i+t) (by omega))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (down (k+t) (by omega)) (ih (by omega))

theorem bin_peak_lower (r n k : Nat) (hr : 0 < r) (hk : 0 < k) (hn : n = k*(r+1)) :
    (r+1)^n ≤ 4*k*binWeight r n k := by
  have total : prefixSum (fun i => i*binWeight r n i) (n+1) = k*(r+1)^n := by
    cases n with
    | zero => have := Nat.mul_pos hk (show 0 < r+1 by omega); omega
    | succ n =>
      rw [prefix_push,Nat.zero_mul,Nat.zero_add]
      simp only [bin_shift,prefix_scale,bin_mass,Nat.pow_succ]
      rw [← Nat.mul_assoc,Nat.mul_right_comm k,← hn]
  let B := binWeight r n k
  have partialBound (t : Nat) :
      2*k*prefixSum (binWeight r n) t ≤
        min t (2*k)*(2*k*B) + prefixSum (fun i => i*binWeight r n i) t := by
    induction t with
    | zero => simp [prefixSum]
    | succ t ih =>
      rw [prefixSum,Nat.mul_add,prefixSum.eq_2 (fun i => i*binWeight r n i) t]
      by_cases h : t < 2*k
      · have := Nat.mul_le_mul_left (2*k) (show binWeight r n t ≤ B from bin_peak r n k hr hn t)
        rw [Nat.min_eq_left h,Nat.succ_mul t]
        rw [Nat.min_eq_left (by omega : t ≤ 2*k)] at ih
        omega
      · have := Nat.mul_le_mul_right (binWeight r n t) (show 2*k ≤ t by omega)
        rw [Nat.min_eq_right (by omega : 2*k ≤ t+1)]
        rw [Nat.min_eq_right (by omega : 2*k ≤ t)] at ih
        omega
  have h := partialBound (n+1)
  rw [bin_mass,total,Nat.mul_assoc] at h
  have h' := Nat.mul_le_mul_right (2*k*B) (Nat.min_le_right (n+1) (2*k))
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [show k*(4*k*binWeight r n k) = 2*k*(2*k*B) by unfold B; grind]
  omega

variable {n : Nat}

/-- k-subsets in the order inherited from the input list. -/
def traceSubsets {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::l, k+1 => (traceSubsets l k).map (List.cons x) ++ traceSubsets l (k+1)

theorem trace_subsets_length {α : Type} (l : List α) (k : Nat) :
    (traceSubsets l k).length = subChoices l.length k := by
  induction l generalizing k with
  | nil => cases k <;> simp [traceSubsets,subChoices]
  | cons x l ih => cases k <;> simp [traceSubsets,subChoices,ih]

theorem trace_subset_mem {α : Type} {l s : List α} {k : Nat} (h : s ∈ traceSubsets l k) :
    s.Sublist l ∧ s.length = k := by
  induction l generalizing k s with
  | nil => cases k <;> simp_all [traceSubsets]
  | cons x l ih =>
    cases k with
    | zero => simp [traceSubsets] at h; simp [h]
    | succ k =>
      rw [traceSubsets,List.mem_append] at h
      rcases h with h|h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        exact ⟨(ih hu).1.cons_cons _,by simp [(ih hu).2]⟩
      exact ⟨(ih h).1.cons _,(ih h).2⟩

abbrev TracePlacement (n : Nat) := VertexSet n × Fin n

def tracePlacements (n k : Nat) : List (TracePlacement n) :=
  (traceSubsets (List.finRange n) k).flatMap (fun s => s.map (Prod.mk s))

theorem trace_placements_length (n k : Nat) :
    (tracePlacements n k).length = subChoices n k * k := by
  unfold tracePlacements
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_congr_left (g := fun _ => k) (fun _ h => (trace_subset_mem h).2),
    ← tally,tally_const,trace_subsets_length,List.length_finRange]

theorem trace_placement_mem {k : Nat} {a : TracePlacement n} (h : a ∈ tracePlacements n k) :
    a.1.Nodup ∧ a.1.length = k ∧ a.2 ∈ a.1 := by
  obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ⟨(trace_subset_mem hs).1.nodup (List.nodup_finRange n),(trace_subset_mem hs).2,hx⟩

def traceSuccess (a : TracePlacement n) (w : FairWord n) :=
  traceRows a.1 a.2 a.2 (List.finRange n) w

theorem trace_success_count {k : Nat} {a : TracePlacement n} (ha : a ∈ tracePlacements n k) :
    eventCount (traceSuccess a) = transitionWords n k k := by
  obtain ⟨nd,len,hx⟩ := trace_placement_mem ha
  have h := trace_rows_count a.1 a.2 a.2 (List.finRange n) nd hx (List.nodup_finRange _)
  rw [matched_length _ nd,List.length_finRange,len,traceLoss,ite_eq_left rfl,
    ← weight_rescale n k (len ▸ vertices_le _ nd)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := n) (Nat.two_pow_pos k))
  unfold traceSuccess
  rw [h,transitionWords]
  ac_rfl

theorem trace_success_missing {k : Nat} {a : TracePlacement n} (ha : a ∈ tracePlacements n k)
    {w : FairWord n} (h : traceSuccess a w) : ¬ allSingletons (fairRows n w) := by
  intro all
  have hx := (trace_placement_mem ha).2.2
  have ind (u v) (hu : u ∈ a.1) (hv : v ∈ a.1) : ¬ fairRows n w u v := by
    have row := h u (List.mem_finRange _)
    rw [traceRow,ite_eq_left hu] at row
    exact row v hv
  obtain ⟨z,e,only⟩ := all (fun t => t ∈ a.1) ind a.2 hx
  by_cases hz : z ∈ a.1
  · exact ind z _ hz hx e
  have row := h z (List.mem_finRange _)
  rw [traceRow,ite_eq_right hz] at row
  exact row.1 (fun t ht => ⟨only t ht,fun eq => eq.symm ▸ e⟩)

theorem trace_first_exact (n k : Nat) :
    tally (List.finRange (wordCount n)) (witnessesAt (tracePlacements n k) traceSuccess) =
      subChoices n k * k * transitionWords n k k := by
  rw [witness_first,tally,List.map_congr_left (g := fun _ => transitionWords n k k)
    (fun _ h => trace_success_count h),← tally,tally_const,trace_placements_length]

theorem trace_first_lower (n k : Nat) (hk : 0 < k) (hn : n = k*2^k) :
    wordCount n ≤ 4 * tally (List.finRange (wordCount n))
      (witnessesAt (tracePlacements n k) traceSuccess) := by
  have hp : 1 < 2^k := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have kn : k ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h := bin_peak_lower (2^k-1) n k (by omega) hk (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k),hn])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k),binWeight] at h
  rw [trace_first_exact,← weight_rescale n k kn]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  exact Nat.le_of_eq (by unfold transitionWords; ac_rfl)

end RandomKripke
