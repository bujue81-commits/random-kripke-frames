import RandomKripke.FairTwoSteps

/-! Exact conditional counts. The earlier condition p may be arbitrary,
provided the new coordinates leave it invariant. Conditioning never
involves division, so the empty condition causes no difficulty. -/

namespace RandomKripke

variable {n : Nat}

abbrev wordCount (n : Nat) := 2^(n*n)

noncomputable def eventCount (p : FairWord n → Prop) :=
  badCount (fun w => ¬ p w) (List.finRange (wordCount n))

theorem event_congr {p q : FairWord n → Prop} (h : ∀ w, p w ↔ q w) :
    eventCount p = eventCount q := by
  rw [show p = q from funext (fun w => propext (h w))]

theorem event_mono {p q : FairWord n → Prop} (h : ∀ w, p w → q w) :
    eventCount p ≤ eventCount q :=
  bad_count_mono (fun w hq hp => hq (h w hp)) _

theorem event_all {p : FairWord n → Prop} (h : ∀ w, p w) :
    eventCount p = wordCount n := by
  unfold eventCount
  rw [bad_count_full (fun w => ¬p w) (fun w he => he (h w)),List.length_finRange]

theorem event_none {p : FairWord n → Prop} (h : ∀ w, ¬ p w) : eventCount p = 0 := by
  unfold eventCount
  generalize List.finRange (wordCount n) = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [badCount,ih]; simp [h a]

theorem event_split (p q : FairWord n → Prop) :
    eventCount (fun w => p w ∧ q w) + eventCount (fun w => p w ∧ ¬ q w) =
      eventCount p := by
  have h := bad_count_split (fun w => ¬ p w) q (List.finRange (wordCount n))
  unfold eventCount
  simpa only [Classical.not_and_iff_not_or_not,Classical.not_not,Nat.add_comm] using h

theorem event_union (p q : FairWord n → Prop) :
    eventCount (fun w => p w ∨ q w) ≤ eventCount p + eventCount q := by
  unfold eventCount
  simp only [not_or]
  exact bad_count_union _ _ _

abbrev VertexSet (n : Nat) := List (Fin n)

def missesRow (x : Fin n) (s : VertexSet n) (w : FairWord n) :=
  ∀ y ∈ s, ¬ fairRows n w x y

def rowPattern (s t l : VertexSet n) (w : FairWord n) :=
  ∀ x ∈ l, x ∈ t ↔ missesRow x s w

def columnEvent (s t : VertexSet n) (w : FairWord n) :=
  ∀ x, x ∈ t ↔ missesRow x s w

def untouched (p : FairWord n → Prop) (x : Fin n) (s : VertexSet n) :=
  ∀ y ∈ s, ∀ w, p (flipEdge x y w) ↔ p w

theorem miss_stable {u v x : Fin n} {s : VertexSet n}
    (h : u ≠ x ∨ v ∉ s) (w : FairWord n) :
    missesRow x s (flipEdge u v w) ↔ missesRow x s w := by
  unfold missesRow
  apply forall_congr'
  intro y
  by_cases hy : y ∈ s
  · have ne : u ≠ x ∨ v ≠ y := h.imp_right (fun hv e => hv (e.symm ▸ hy))
    rw [flip_edge_other w ne]
  · simp [hy]

theorem single_row_count (p : FairWord n → Prop) (x : Fin n) (s : VertexSet n)
    (hd : s.Nodup) (h : untouched p x s) :
    2^s.length * eventCount (fun w => p w ∧ missesRow x s w) = eventCount p := by
  induction s with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact event_congr (by simp [missesRow])
  | cons y s ih =>
    obtain ⟨hy,hs⟩ := List.nodup_cons.mp hd
    let q := fun w => p w ∧ missesRow x s w
    have hq : ∀ w, (¬ q (flipEdge x y w)) ↔ ¬ q w :=
      fun w => not_congr (and_congr (h y (by simp) w) (miss_stable (Or.inr hy) w))
    have hf := fair_half (fun w => ¬ q w) (fun w => fairRows n w x y)
      (flipEdge x y) (flip_edge_twice x y) hq (flip_edge_self x y)
    have half : 2*eventCount (fun w => p w ∧ missesRow x (y::s) w) = eventCount q := by
      unfold eventCount
      rw [show (fun w => ¬ (p w ∧ missesRow x (y::s) w)) =
          (fun w => ¬ q w ∨ fairRows n w x y) from by
        funext w
        apply propext
        simp only [q,missesRow,List.forall_mem_cons]
        grind]
      exact hf
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,half]
    exact ih hs (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem single_hit_count (p : FairWord n → Prop) (x : Fin n) (s : VertexSet n)
    (hd : s.Nodup) (h : untouched p x s) :
    2^s.length * eventCount (fun w => p w ∧ ¬ missesRow x s w) =
      (2^s.length-1)*eventCount p := by
  have hh := congrArg (fun z => 2^s.length*z) (event_split p (missesRow x s))
  rw [Nat.mul_add,single_row_count p x s hd h] at hh
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem pattern_count (p : FairWord n → Prop) (s t l : VertexSet n)
    (hd : s.Nodup) (hn : l.Nodup) (fresh : ∀ x ∈ l, untouched p x s) :
    (2^s.length)^l.length * eventCount (fun w => p w ∧ rowPattern s t l w) =
      (2^s.length-1)^(l.length-(l.filter (fun x => decide (x ∈ t))).length) * eventCount p := by
  induction l with
  | nil =>
    simp only [List.length_nil,List.filter_nil,Nat.sub_zero,Nat.pow_zero,Nat.one_mul]
    exact event_congr (by simp [rowPattern])
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    have hi := ih hl (fun z hz => fresh z (List.mem_cons_of_mem _ hz))
    let q := fun w => p w ∧ rowPattern s t l w
    have stable : untouched q x s := by
      intro y hy w
      refine and_congr (fresh x (by simp) y hy w) ?_
      unfold rowPattern
      apply forall_congr'
      intro z
      by_cases hz : z ∈ l
      · have ne : x ≠ z := fun e => hx (e.symm ▸ hz)
        rw [miss_stable (Or.inl ne)]
      · simp [hz]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    by_cases ht : x ∈ t
    · have he : (fun w => p w ∧ rowPattern s t (x::l) w) =
          (fun w => q w ∧ missesRow x s w) := by
        funext w
        simp [q,rowPattern,ht,and_left_comm,and_comm]
      rw [he,single_row_count q x s hd stable]
      simpa only [List.filter_cons,decide_eq_true ht,↓reduceIte,List.length_cons,
        Nat.succ_sub_succ] using hi
    · have he : (fun w => p w ∧ rowPattern s t (x::l) w) =
          (fun w => q w ∧ ¬ missesRow x s w) := by
        funext w
        simp [q,rowPattern,ht,and_left_comm,and_comm]
      have hle := List.length_filter_le (fun z => decide (z ∈ t)) l
      rw [he,single_hit_count q x s hd stable,Nat.mul_left_comm]
      simp only [List.filter_cons,decide_eq_false ht,Bool.false_eq_true,↓reduceIte]
      rw [show l.length+1 - (l.filter (fun z => decide (z ∈ t))).length =
        l.length - (l.filter (fun z => decide (z ∈ t))).length + 1 by omega,
        Nat.pow_succ (2^s.length-1)]
      unfold q
      rw [hi]
      ac_rfl

def transitionWords (n a b : Nat) := 2^((n-a)*n) * (2^a-1)^(n-b)

theorem weight_rescale (n a : Nat) (ha : a ≤ n) :
    2^((n-a)*n) * (2^a)^n = wordCount n := by
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.add_mul,Nat.sub_add_cancel ha]

theorem vertices_le (s : VertexSet n) (hd : s.Nodup) : s.length ≤ n := by
  have he := hd.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  rwa [List.length_finRange] at he

theorem matched_length (t : VertexSet n) (ht : t.Nodup) :
    ((List.finRange n).filter (fun x => decide (x ∈ t))).length = t.length := by
  let l := (List.finRange n).filter (fun x => decide (x ∈ t))
  have hl : l.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have e (x : Fin n) : x ∈ l ↔ x ∈ t := by simp [l,List.mem_finRange]
  exact Nat.le_antisymm (hl.length_le_of_subset (fun {_} => (e _).mp))
    (ht.length_le_of_subset (fun {_} => (e _).mpr))

theorem column_count (p : FairWord n → Prop) (s t : VertexSet n)
    (hs : s.Nodup) (ht : t.Nodup) (fresh : ∀ x, untouched p x s) :
    wordCount n * eventCount (fun w => p w ∧ columnEvent s t w) =
      transitionWords n s.length t.length * eventCount p := by
  have h := pattern_count p s t (List.finRange n) hs (List.nodup_finRange n) (fun x _ => fresh x)
  have he : rowPattern s t (List.finRange n) = columnEvent s t := by
    funext w
    simp [columnEvent,rowPattern,List.mem_finRange]
  rw [matched_length t ht,List.length_finRange,he] at h
  rw [← weight_rescale n s.length (vertices_le s hs),Nat.mul_assoc,h,
    transitionWords,Nat.mul_assoc]

theorem column_stable {u v : Fin n} {s t : VertexSet n} (hv : v ∉ s) (w : FairWord n) :
    columnEvent s t (flipEdge u v w) ↔ columnEvent s t w := by
  unfold columnEvent
  apply forall_congr'
  intro x
  rw [miss_stable (Or.inr hv)]

end RandomKripke
