import RandomKripke.CrossRatio

/-! Finite union bounds with integer multipliers. -/
namespace RandomKripke
variable {n D W : Nat}

theorem cross_list_budget {α : Type} (l : List α) (P : α → FairWord n → Prop)
    (h : ∀ x ∈ l, D*l.length * eventCount (P x) ≤ W) :
    D * eventCount (fun w => ∃ x ∈ l, P x w) ≤ W := by
  by_cases len : 0 < l.length
  · have e := event_many l P (D*l.length) W (fun _ => 1) (by simpa using h)
    rw [show (l.map (fun _ => 1)).sum = l.length by
      change tally l _ = _
      rw [tally_const,Nat.mul_one],Nat.mul_comm D,Nat.mul_assoc,Nat.mul_comm W] at e
    exact Nat.le_of_mul_le_mul_left e len
  rw [List.length_eq_zero_iff.mp (by omega : l.length = 0),
    event_none (by simp),Nat.mul_zero]
  exact Nat.zero_le _

theorem cross_prefix_budget (m : Nat) (P : Nat → FairWord n → Prop) (f : Nat → Nat)
    (h : ∀ i, D * eventCount (P i) ≤ W * f i) :
    D * eventCount (fun w => ∃ i < m, P i w) ≤ W * prefixSum f m := by
  induction m with
  | zero => rw [event_none (by simp),Nat.mul_zero]; exact Nat.zero_le _
  | succ m ih =>
    have e : eventCount (fun w => ∃ i < m+1, P i w) ≤
        eventCount (fun w => ∃ i < m, P i w) + eventCount (P m) := by
      apply Nat.le_trans _ (event_union _ _)
      apply event_mono
      rintro w ⟨i,hi,p⟩
      by_cases eq : i = m
      · exact Or.inr (eq ▸ p)
      exact Or.inl ⟨i,by omega,p⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    rw [prefixSum,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add ih (h m)

/-- The majorant 1/(i(i+1)) sums to m/(m+1). -/
theorem cross_series_budget (m : Nat) (P : Nat → FairWord n → Prop)
    (h : ∀ i, 0 < i → D * (i*(i+1)) * eventCount (P i) ≤ W) :
    D * eventCount (fun w => ∃ i, 0 < i ∧ i ≤ m ∧ P i w) ≤ W := by
  let F := fun j w => ∃ i, 0 < i ∧ i ≤ j ∧ P i w
  have aux (j : Nat) : (j+1)*(D * eventCount (F j)) ≤ j * W := by
    induction j with
    | zero =>
      rw [event_none (p := F 0) (by simp [F]; grind),Nat.mul_zero,Nat.mul_zero,Nat.zero_mul]
      exact Nat.le_refl _
    | succ j ih =>
      have e : eventCount (F (j+1)) ≤ eventCount (F j) + eventCount (P (j+1)) := by
        apply Nat.le_trans _ (event_union _ _)
        apply event_mono
        rintro w ⟨i,hp,hi,p⟩
        by_cases eq : i = j+1
        · exact Or.inr (eq ▸ p)
        exact Or.inl ⟨i,hp,by omega,p⟩
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)))
      simp only [Nat.mul_add]
      rw [Nat.mul_left_comm (j+1) (j+1+1) (D*eventCount (F j)),
        show (j+1)*((j+1+1)*(D*eventCount (P (j+1)))) =
          D*((j+1)*(j+1+1))*eventCount (P (j+1)) by ac_rfl]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ih) (h _ (by omega)))
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.succ_mul,
        show ((j+1+1)*j).succ = (j+1)*(j+1) by
          simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega]
      exact Nat.le_refl _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
  exact Nat.le_trans (aux m) (Nat.mul_le_mul_right _ (Nat.le_succ m))

/-- Use canonical subsets for A and one overlap class for B. -/
def crossClass (n a z y : Nat) (w : FairWord n) :=
  ∃ A ∈ traceSubsets (List.finRange n) a,
    ∃ B ∈ overlapClass (List.finRange n) A z y, crossEvent A B w

theorem cross_class_budget (a z y : Nat)
    (h : ∀ (A B : VertexSet n), A.Nodup → B.Nodup → A.length = a →
      (traceShared B A).length = z → (traceDiff B A).length = y →
      D * subChoices n a * subChoices a z * subChoices n y * eventCount (crossEvent A B) ≤ W) :
    D * eventCount (crossClass n a z y) ≤ W := by
  apply cross_list_budget
  intro A ha
  obtain ⟨sub,len⟩ := trace_subset_mem ha
  have na := sub.nodup (List.nodup_finRange _)
  apply cross_list_budget
  intro B hb
  obtain ⟨hs,hz⟩ := List.mem_filter.mp hb
  obtain ⟨sh,di⟩ := of_decide_eq_true hz
  have nb := (trace_subset_mem hs).1.nodup (List.nodup_finRange _)
  rw [trace_subsets_length,List.length_finRange,class_size A na,len,overlapCount,
    ← Nat.mul_assoc (D*subChoices n a)]
  apply Nat.le_trans _ (h A B na nb len sh di)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (choices_mono (Nat.sub_le n a) y))

def crossLevel (n a z : Nat) (w : FairWord n) :=
  0 < z ∧ ∃ y, 0 < y ∧ y ≤ n ∧ a-z ≤ y ∧ crossClass n a z y w

theorem cross_level_budget {a z : Nat} (s : CrossScale n a D) (az : z ≤ a) :
    crossFactor D a * eventCount (crossLevel n a z) ≤ wordCount n := by
  by_cases nz : ¬ 0 < z
  · rw [event_none (p := crossLevel n a z) (fun _ h => nz h.1),Nat.mul_zero]
    exact Nat.zero_le _
  have zp := Nat.lt_of_not_ge (by omega : ¬ z ≤ 0)
  let P := fun y (w : FairWord n) => a-z ≤ y ∧ crossClass n a z y w
  by_cases small : z ≤ a-z
  · have step (y : Nat) :
        crossFactor D a * (2^a)^n * eventCount (P y) ≤ wordCount n * binWeight (hitWords a) n y := by
      by_cases xy : a-z ≤ y
      · apply Nat.le_trans (Nat.mul_le_mul_left _ (event_mono
          (p := P y) (q := crossClass n a z y) (fun _ h => h.2)))
        apply cross_class_budget
        intro A B na nb la sh di
        obtain ⟨ax,sz⟩ := cross_lengths na nb
        have by' := trace_partition_length B A
        rw [sh,la] at ax
        rw [di,la] at sz
        rw [sh,di] at by'
        have ct := cross_count_small na nb
        simp only [crossEdges,List.length_append,grid_length,sh,di,la] at ct
        exact cross_small_ratio s ax by' sz zp (by omega) (by omega) ct
      rw [event_none (p := P y) (fun _ h => xy h.1),Nat.mul_zero]
      exact Nat.zero_le _
    have total := bin_total (hitWords a) n (n+1)
    rw [show hitWords a+1 = 2^a from Nat.sub_add_cancel (Nat.two_pow_pos _)] at total
    have b := Nat.le_trans (cross_prefix_budget (n+1) P _ step) (Nat.mul_le_mul_left _ total)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) (Nat.two_pow_pos a))
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    rw [Nat.mul_comm (wordCount n)] at b
    apply Nat.le_trans _ b
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨_,y,_,le,h⟩
    exact ⟨y,by omega,h⟩
  apply Nat.le_trans _ (cross_series_budget (n := n) (D := crossFactor D a) (W := wordCount n) n P ?_)
  · exact Nat.mul_le_mul_left _ (event_mono (fun _ h => h.2))
  intro y yp
  by_cases xy : a-z ≤ y
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (event_mono
      (p := P y) (q := crossClass n a z y) (fun _ h => h.2)))
    apply cross_class_budget
    intro A B na nb la sh di
    obtain ⟨ax,sz⟩ := cross_lengths na nb
    have by' := trace_partition_length B A
    rw [sh,la] at ax
    rw [di,la] at sz
    rw [sh,di] at by'
    have ct := cross_count_large na nb
    simp only [crossEdges,List.length_append,grid_length,sh,di,la] at ct
    exact cross_large_ratio s ax by' sz yp (by omega) (by omega) ct
  rw [event_none (p := P y) (fun _ h => xy h.1),Nat.mul_zero]
  exact Nat.zero_le _

def crossFound (n : Nat) (w : FairWord n) :=
  ∃ a, 0 < a ∧ a ≤ n ∧ fanWidth 1 n ≤ a+1 ∧ ∃ z ∈ List.range (a+1), crossLevel n a z w

theorem cross_found_count (hn : 2^(2^(40+D)) ≤ n) :
    D * eventCount (crossFound n) ≤ wordCount n := by
  apply cross_series_budget
  intro a _
  by_cases ha : fanWidth 1 n ≤ a+1
  · apply Nat.le_trans (Nat.mul_le_mul_left _
      (event_mono (q := fun w => ∃ z ∈ List.range (a+1), crossLevel n a z w) (fun _ h => h.2)))
    apply cross_list_budget
    intro z hz
    rw [List.length_range]
    exact cross_level_budget (cross_scale hn ha) (Nat.le_of_lt_succ (List.mem_range.mp hz))
  rw [event_none (fun _ h => ha h.1),Nat.mul_zero]
  exact Nat.zero_le _

end RandomKripke
