import RandomKripke.SingletonRatios

/-! Grouping k-subsets by their intersection with fixed columns. -/
namespace RandomKripke
variable {n : Nat}
theorem trace_filter_false {α : Type} (l : List α) : l.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)

def overlapClass (l s : VertexSet n) (j d : Nat) :=
  (traceSubsets l (j+d)).filter (fun t =>
    decide ((traceShared t s).length = j ∧ (traceDiff t s).length = d))

theorem overlap_class_length (l s : VertexSet n) (j d : Nat) :
    (overlapClass l s j d).length =
      subChoices (traceShared l s).length j * subChoices (traceDiff l s).length d := by
  induction l generalizing j d with
  | nil =>
    cases j <;> cases d <;> simp [overlapClass,traceSubsets,traceShared,traceDiff,subChoices]
  | cons x l ih =>
    have base : (overlapClass (x::l) s 0 0).length =
        subChoices (traceShared (x::l) s).length 0 * subChoices (traceDiff (x::l) s).length 0 := by
      have one (m : Nat) : subChoices m 0 = 1 := by cases m <;> rfl
      simp [one,overlapClass,traceSubsets,traceDiff,traceShared]
    by_cases e : x ∈ s
    · cases j with
      | zero =>
        cases d with
        | zero => exact base
        | succ d =>
          have u := ih 0 (d+1)
          have one (m : Nat) : subChoices m 0 = 1 := by cases m <;> rfl
          simpa [overlapClass,traceSubsets,List.filter_map,Function.comp_def,
            traceShared,traceDiff,e,one,trace_filter_false] using u
      | succ j =>
        have eq : (overlapClass (x::l) s (j+1) d).length =
            (overlapClass l s j d).length + (overlapClass l s (j+1) d).length := by
          simp [overlapClass,Nat.succ_add,traceSubsets,List.filter_map,Function.comp_def,
            traceShared,traceDiff,e]
          congr 2
        rw [eq,ih,ih]
        simp [traceShared,traceDiff,e,subChoices,Nat.add_mul]
    cases d with
    | zero =>
      cases j with
      | zero => exact base
      | succ j =>
        have u := ih (j+1) 0
        have one (m : Nat) : subChoices m 0 = 1 := by cases m <;> rfl
        simpa [overlapClass,traceSubsets,List.filter_map,Function.comp_def,
          traceShared,traceDiff,e,one,trace_filter_false] using u
    | succ d =>
      have eq : (overlapClass (x::l) s j (d+1)).length =
          (overlapClass l s j d).length + (overlapClass l s j (d+1)).length := by
        simp [overlapClass,traceSubsets,List.filter_map,Function.comp_def,
          traceShared,traceDiff,e]
        congr 3
      rw [eq,ih,ih]
      simp [traceShared,traceDiff,e,subChoices,Nat.mul_add]

def overlapCount (n k j d : Nat) := subChoices k j * subChoices (n-k) d

theorem class_size (s : VertexSet n) (hs : s.Nodup) (j d : Nat) :
    (overlapClass (List.finRange n) s j d).length = overlapCount n s.length j d := by
  have e : (traceShared (List.finRange n) s).length = s.length := matched_length _ hs
  have h := trace_partition_length (List.finRange n) s
  rw [e,List.length_finRange] at h
  rw [overlap_class_length,e,show (traceDiff (List.finRange n) s).length = n-s.length by omega]
  rfl

theorem class_tally (k : Nat) (s : VertexSet n) (F : VertexSet n → Nat) :
    tally (traceSubsets (List.finRange n) k) F =
      prefixSum (fun j => tally (overlapClass (List.finRange n) s j (k-j)) F) (k+1) := by
  let L := traceSubsets (List.finRange n) k
  let p := fun j (t : VertexSet n) => decide ((traceShared t s).length = j ∧
    (traceDiff t s).length = k-j)
  let u := fun i (t : VertexSet n) => decide ((traceShared t s).length < i)
  have step (i : Nat) (hi : i ≤ k+1) :
      tally (L.filter (u i)) F =
        prefixSum (fun j => tally (overlapClass (List.finRange n) s j (k-j)) F) i := by
    induction i with
    | zero => simp [u,prefixSum,tally,trace_filter_false]
    | succ i ih =>
      have eq : overlapClass (List.finRange n) s i (k-i) = L.filter (p i) := by
        unfold overlapClass
        rw [Nat.add_sub_of_le (by omega : i ≤ k)]
      rw [prefixSum,← ih (by omega),eq]
      suffices ∀ l : List (VertexSet n), (∀ t ∈ l, t.length = k) →
          tally (l.filter (u (i+1))) F = tally (l.filter (u i)) F + tally (l.filter (p i)) F from
        this L (fun _ h => (trace_subset_mem h).2)
      intro l
      induction l with
      | nil => simp [tally]
      | cons t l ih =>
        intro h
        have b := h t (by simp)
        have a := trace_partition_length t s
        have c := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
        rw [List.filter_cons,List.filter_cons,List.filter_cons]
        split <;> split <;> split <;> (try simp only [tally_cons]) <;>
          simp only [u,p,decide_eq_true_eq] at * <;> omega
  have e : L.filter (u (k+1)) = L := by
    apply List.filter_eq_self.mpr
    intro t ht
    have := (trace_subset_mem ht).2
    have := trace_partition_length t s
    exact decide_eq_true (by omega)
  simpa only [e] using step (k+1) (Nat.le_refl _)

end RandomKripke
