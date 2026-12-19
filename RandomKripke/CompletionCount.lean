import RandomKripke.CompletionTail

/-! S consists of a core and one mark. Partition successful placements by
the outside rows E blank on S. Columns in E are fresh for this partition. -/
namespace RandomKripke
variable {n k m c : Nat}

def coreRow (s : VertexSet n) (x z : Fin n) (w : FairWord n) :=
  ¬ missesRow z s w ∧ ¬ traceWord s z x w

theorem core_count (s : VertexSet n) (x z : Fin n) (p : FairWord n → Prop)
    (hs : s.Nodup) (hx : x ∈ s) (fresh : untouched p z s) :
    2^s.length * eventCount (fun w => p w ∧ coreRow s x z w) =
      (2^s.length-2)*eventCount p := by
  have h := congrArg (fun a => 2^s.length*a)
    (event_both_avoid p (missesRow z s) (traceWord s z x))
  have no : ∀ w, ¬ (p w ∧ missesRow z s w ∧ traceWord s z x w) :=
    fun _ u => u.2.1 x hx ((u.2.2 x hx).mpr rfl)
  simp only [Nat.mul_add,single_row_count p z s hs fresh,trace_word_count s z x p hs fresh,
    event_none no,Nat.mul_zero] at h
  unfold coreRow
  rw [Nat.sub_mul]
  omega

def corePattern (s t : VertexSet n) (x : Fin n) (l : VertexSet n) (w : FairWord n) :=
  ∀ z ∈ l, if z ∈ t then missesRow z s w else coreRow s x z w

theorem core_pattern_count (s t : VertexSet n) (x : Fin n) (l : VertexSet n)
    (hs : s.Nodup) (hx : x ∈ s) (hl : l.Nodup) :
    (2^s.length)^l.length * eventCount (corePattern s t x l) =
      (2^s.length-2)^(l.length-(l.filter (fun z => decide (z ∈ t))).length) * wordCount n := by
  induction l with
  | nil =>
    rw [event_all (p := corePattern s t x []) (by simp [corePattern])]
    simp
  | cons z l ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hl
    have hi := ih nd
    let p := corePattern s t x l
    have fresh : untouched p z s := by
      intro v _ w
      unfold p corePattern
      apply forall_congr'
      intro u
      by_cases hu : u ∈ l
      · have hzu : z ≠ u := by grind
        simp only [coreRow,missesRow,traceWord,flip_edge_other w (Or.inl hzu)]
      · simp [hu]
    have e : corePattern s t x (z::l) = fun w =>
        p w ∧ (if z ∈ t then missesRow z s w else coreRow s x z w) := by
      funext w
      simp [corePattern,p,and_comm]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,e]
    by_cases ht : z ∈ t
    · simp only [ite_eq_left ht,single_row_count p z s hs fresh,List.filter_cons,
        decide_eq_true ht,↓reduceIte,List.length_cons,Nat.succ_sub_succ]
      exact hi
    · have hle := List.length_filter_le (fun v => decide (v ∈ t)) l
      simp only [ite_eq_right ht,core_count s x z p hs hx fresh,
        List.filter_cons,decide_eq_false ht,Bool.false_eq_true,↓reduceIte]
      rw [show l.length+1 - (l.filter (fun v => decide (v ∈ t))).length =
        l.length - (l.filter (fun v => decide (v ∈ t))).length + 1 by omega,
        Nat.pow_succ (2^s.length-2),Nat.mul_left_comm]
      unfold p
      rw [hi]
      ac_rfl

def splitPlacement (a : TracePlacement n) (e : VertexSet n) :=
  corePattern a.1 (a.1++e) a.2 (List.finRange n)

def splitWords (n k i : Nat) := 2^((n-k)*n)*(2^k-2)^(n-k-i)

theorem split_count {a : TracePlacement n} (ha : a ∈ tracePlacements n k)
    {e : VertexSet n} (nd : (a.1++e).Nodup) :
    eventCount (splitPlacement a e) = splitWords n k e.length := by
  obtain ⟨hs,len,hx⟩ := trace_placement_mem ha
  have h := core_pattern_count _ _ (List.finRange n) hs hx (List.nodup_finRange _)
    (t := a.1++e)
  rw [matched_length _ nd,List.length_finRange,List.length_append,len,
    ← weight_rescale n k (len ▸ vertices_le _ hs)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := n) (Nat.two_pow_pos k))
  unfold splitPlacement
  rw [h,splitWords,Nat.sub_sub]
  ac_rfl

def hitsReserve (e : VertexSet n) (w : FairWord n) := ∀ z, ∃ u ∈ e, fairRows n w z u

def failedSplit (a : TracePlacement n) (e : VertexSet n) (w : FairWord n) :=
  splitPlacement a e w ∧ ¬ hitsReserve e w

theorem split_failure {a : TracePlacement n} {e : VertexSet n} (nd : (a.1++e).Nodup) :
    2^e.length * eventCount (failedSplit a e) ≤ n * eventCount (splitPlacement a e) := by
  let P := splitPlacement a e
  have fresh (z) : untouched P z e := by
    intro v hv w
    have out : v ∉ a.1 := fun h => (List.nodup_append.mp nd).2.2 v h v hv rfl
    have eq (u) : traceWord a.1 u a.2 (flipEdge z v w) ↔ traceWord a.1 u a.2 w := by
      unfold traceWord
      apply forall_congr'
      intro y
      by_cases hy : y ∈ a.1
      · rw [flip_edge_other w (Or.inr (by grind : v ≠ y))]
      · simp [hy]
    simp only [P,splitPlacement,corePattern,coreRow,eq,miss_stable (Or.inr out)]
  have b := event_many (List.finRange n) (fun z w => P w ∧ missesRow z e w)
    (2^e.length) 1 (fun _ => eventCount P) (fun z _ => by
      rw [Nat.one_mul,single_row_count _ _ _ (List.nodup_append.mp nd).2.1 (fresh z)]; exact Nat.le_refl _)
  rw [Nat.one_mul,← tally,tally_const,List.length_finRange] at b
  apply Nat.le_trans _ b
  apply Nat.mul_le_mul_left
  apply event_mono
  rintro w ⟨hp,no⟩
  obtain ⟨z,hz⟩ := Classical.not_forall.mp no
  exact ⟨z,List.mem_finRange _,hp,fun u hu edge => hz ⟨u,hu,edge⟩⟩

end RandomKripke
