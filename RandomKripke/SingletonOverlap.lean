import RandomKripke.SingletonMean

/-! Joint tests on two k-sets of columns. Write j for the intersection size,
d = k-j, q = 2^k, h = 2^d. In the common denominator q*h, a shared source
costs 1, an exclusive source at most h, an outside source at most q*h-2*h+1. -/
namespace RandomKripke
variable {n : Nat}

def traceDiff (t s : VertexSet n) := t.filter (fun u => !decide (u ∈ s))
def traceShared (t s : VertexSet n) := t.filter (fun u => decide (u ∈ s))

theorem trace_diff_mem (t s : VertexSet n) (u : Fin n) :
    u ∈ traceDiff t s ↔ u ∈ t ∧ u ∉ s := by simp [traceDiff]

theorem trace_shared_mem (t s : VertexSet n) (u : Fin n) :
    u ∈ traceShared t s ↔ u ∈ t ∧ u ∈ s := by simp [traceShared]

theorem trace_partition_length (t s : VertexSet n) :
    (traceShared t s).length + (traceDiff t s).length = t.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm _ _).length_eq

def jointRows (a b : TracePlacement n) (l : VertexSet n) (w : FairWord n) :=
  ∀ z ∈ l, traceRow a.1 a.2 a.2 z w ∧ traceRow b.1 b.2 b.2 z w

theorem joint_fresh (a b : TracePlacement n) (l : VertexSet n) (z : Fin n)
    (hz : z ∉ l) (s : VertexSet n) : untouched (jointRows a b l) z s := by
  intro t _ w
  unfold jointRows
  apply forall_congr'
  intro u
  by_cases hu : u ∈ l
  · have hzu : z ≠ u := by grind
    simp only [traceRow,missesRow,traceWord,flip_edge_other w (Or.inl hzu)]
  · simp [hu]

theorem event_both_avoid (p A B : FairWord n → Prop) :
    eventCount (fun w => p w ∧ ¬ A w ∧ ¬ B w) +
      eventCount (fun w => p w ∧ A w) + eventCount (fun w => p w ∧ B w) =
    eventCount p + eventCount (fun w => p w ∧ A w ∧ B w) := by
  have u := event_split (fun w => p w ∧ ¬ A w) B
  have v := event_split (fun w => p w ∧ B w) A
  rw [show (fun w => (p w ∧ B w) ∧ A w) = (fun w => p w ∧ A w ∧ B w)
    by funext; simp [and_left_comm,and_comm],
    show (fun w => (p w ∧ B w) ∧ ¬ A w) = (fun w => (p w ∧ ¬ A w) ∧ B w)
    by funext; simp [and_left_comm,and_comm,and_assoc]] at v
  rw [show (fun w => (p w ∧ ¬ A w) ∧ ¬ B w) = (fun w => p w ∧ ¬ A w ∧ ¬ B w)
    by simp [and_assoc]] at u
  have := event_split p A
  omega

theorem shared_columns_words (s t : VertexSet n) (z x y : Fin n)
    (p : FairWord n → Prop) (hs : s.Nodup) (ht : t.Nodup)
    (fresh : ∀ l, untouched p z l) :
    2^s.length * 2^(traceDiff t s).length *
      eventCount (fun w => p w ∧ traceWord s z x w ∧ traceWord t z y w) ≤ eventCount p := by
  let u := traceDiff t s
  have nd : u.Nodup := List.Pairwise.filter _ ht
  have keep : untouched (fun w => p w ∧ traceWord s z x w) z u := by
    intro v hv w
    have out := ((trace_diff_mem t s v).mp hv).2
    refine and_congr (fresh u v hv w) ?_
    unfold traceWord
    apply forall_congr'
    intro b
    by_cases hb : b ∈ s
    · rw [flip_edge_other w (Or.inr (by grind : v ≠ b))]
    · simp [hb]
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2^s.length * (2^u.length *
        eventCount (fun w => (p w ∧ traceWord s z x w) ∧ traceWord u z y w)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (event_mono (fun w h =>
        ⟨⟨h.1,h.2.1⟩,fun b hb => h.2.2 b ((trace_diff_mem t s b).mp hb).1⟩)))
    _ = _ := by rw [trace_word_count _ _ _ _ nd keep,trace_word_count _ _ _ _ hs (fresh s)]

def outsideWords (q h : Nat) := q*h+1-2*h

theorem outside_count (s t : VertexSet n) (z x y : Fin n)
    (p : FairWord n → Prop) (hs : s.Nodup) (ht : t.Nodup) (len : t.length = s.length)
    (fresh : ∀ l, untouched p z l) :
    2^s.length * 2^(traceDiff t s).length *
      eventCount (fun w => p w ∧ ¬ traceWord s z x w ∧ ¬ traceWord t z y w) ≤
        outsideWords (2^s.length) (2^(traceDiff t s).length) * eventCount p := by
  let h := 2^(traceDiff t s).length
  have e := congrArg (fun a => h * (2^s.length * a))
    (event_both_avoid p (traceWord s z x) (traceWord t z y))
  have ht' := trace_word_count t z y p ht (fresh t)
  rw [len] at ht'
  simp only [Nat.mul_add,trace_word_count s z x p hs (fresh s),ht'] at e
  have u := shared_columns_words s t z x y p hs ht fresh
  rw [Nat.mul_comm (2^s.length),Nat.mul_assoc] at u
  change h * _ ≤ _ at u
  change 2^s.length * h * _ ≤ outsideWords _ h * _
  rw [outsideWords,Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^s.length),
    Nat.mul_assoc,Nat.mul_assoc h (2^s.length),Nat.mul_assoc 2]
  omega

def jointCost (s t : VertexSet n) (z : Fin n) :=
  let h := 2^(traceDiff t s).length
  if z ∈ s then (if z ∈ t then 1 else h)
  else if z ∈ t then h else outsideWords (2^s.length) h

theorem joint_step (s t : VertexSet n) (z x y : Fin n)
    (p : FairWord n → Prop) (hs : s.Nodup) (ht : t.Nodup) (len : t.length = s.length)
    (fresh : ∀ l, untouched p z l) :
    2^s.length * 2^(traceDiff t s).length *
      eventCount (fun w => p w ∧ traceRow s x x z w ∧ traceRow t y y z w) ≤
        jointCost s t z * eventCount p := by
  by_cases h : z ∈ s
  · by_cases g : z ∈ t
    · let l := s ++ traceDiff t s
      have nd : l.Nodup := List.nodup_append.mpr ⟨hs,List.Pairwise.filter _ ht,by
        intro a ha b hb e
        exact ((trace_diff_mem t s b).mp hb).2 (e ▸ ha)⟩
      simp only [jointCost,h,g,traceRow,↓reduceIte,Nat.one_mul]
      rw [← Nat.pow_add,← List.length_append]
      apply Nat.le_trans _ (Nat.le_of_eq (single_row_count p z l nd (fresh _)))
      apply Nat.mul_le_mul_left
      apply event_mono
      rintro w ⟨hp,a,b⟩
      refine ⟨hp,fun u hu => ?_⟩
      exact (List.mem_append.mp hu).elim (a u) (fun hu => b u ((trace_diff_mem t s u).mp hu).1)
    simp only [jointCost,h,g,traceRow,↓reduceIte]
    rw [Nat.mul_comm (2^s.length),Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.le_of_eq (single_row_count p z s hs (fresh _)))
    exact Nat.mul_le_mul_left _ (event_mono (fun _ a => ⟨a.1,a.2.1⟩))
  by_cases g : z ∈ t
  · simp only [jointCost,h,g,traceRow,↓reduceIte]
    rw [Nat.mul_comm (2^s.length),Nat.mul_assoc,← len]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.le_of_eq (single_row_count p z t ht (fresh _)))
    exact Nat.mul_le_mul_left _ (event_mono (fun _ a => ⟨a.1,a.2.2⟩))
  simpa only [jointCost,h,g,traceRow,↓reduceIte,and_self] using
    outside_count s t z x y p hs ht len fresh

theorem joint_block (a b : TracePlacement n) (hs : a.1.Nodup) (ht : b.1.Nodup)
    (len : b.1.length = a.1.length) (l r : VertexSet n) (nd : (l++r).Nodup)
    (C : Nat) (cost : ∀ z ∈ l, jointCost a.1 b.1 z = C) :
    (2^a.1.length * 2^(traceDiff b.1 a.1).length)^l.length *
      eventCount (jointRows a b (l++r)) ≤ C^l.length * eventCount (jointRows a b r) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    have u := joint_step a.1 b.1 z a.2 b.2 _ hs ht len (joint_fresh a b _ z nd.1)
    rw [cost z (by simp)] at u
    have e : jointRows a b ((z::l)++r) = fun w =>
        jointRows a b (l++r) w ∧ traceRow a.1 a.2 a.2 z w ∧ traceRow b.1 b.2 b.2 z w := by
      funext w
      simp only [jointRows,List.cons_append,List.forall_mem_cons,and_comm]
    rw [e,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ' (m := C),Nat.mul_assoc C]
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih nd.2 (fun v hv => cost v (List.mem_cons_of_mem _ hv)))

theorem joint_bound {k : Nat} (a b : TracePlacement n)
    (ha : a ∈ tracePlacements n k) (hb : b ∈ tracePlacements n k) :
    let q := 2^k
    let d := (traceDiff b.1 a.1).length
    let h := 2^d
    (q*h)^n * eventCount (fun w => traceSuccess a w ∧ traceSuccess b w) ≤
      h^(d+d) * (outsideWords q h)^(n-(k+d)) * wordCount n := by
  obtain ⟨hs,ls,_⟩ := trace_placement_mem ha
  obtain ⟨ht,lt,_⟩ := trace_placement_mem hb
  let u := traceShared b.1 a.1
  let v := traceDiff b.1 a.1 ++ traceDiff a.1 b.1
  let r := traceDiff (List.finRange n) (u++v)
  let d := (traceDiff b.1 a.1).length
  have e : u.Perm (traceShared a.1 b.1) := by
    apply (List.perm_ext_iff_of_nodup (show u.Nodup from List.Pairwise.filter _ ht) (show (traceShared a.1 b.1).Nodup from List.Pairwise.filter _ hs)).mpr
    simp [u,trace_shared_mem,and_comm]
  have len : u.length + d = k := (trace_partition_length _ _).trans lt
  have vl : v.length = d+d := by
    have f := trace_partition_length a.1 b.1
    rw [← e.length_eq,ls] at f
    unfold v
    rw [List.length_append]
    unfold d at *
    omega
  have perm : (u++(v++r)).Perm (List.finRange n) := by
    have nd : (u++v).Nodup := by
      simp only [u,v,List.nodup_append]
      refine ⟨List.Pairwise.filter _ ht,
        ⟨List.Pairwise.filter _ ht,List.Pairwise.filter _ hs,?_⟩,?_⟩ <;>
        simp only [List.mem_append,trace_shared_mem,trace_diff_mem] <;> grind
    rw [← List.append_assoc,List.perm_ext_iff_of_nodup _ (List.nodup_finRange _)]
    · simp [r,trace_diff_mem,List.mem_finRange]; grind
    · exact List.nodup_append.mpr ⟨nd,List.Pairwise.filter _ (List.nodup_finRange n),
        fun z hz t h e => ((trace_diff_mem _ _ _).mp h).2 (e ▸ hz)⟩
  have nd := perm.nodup_iff.mpr (List.nodup_finRange _)
  have full := perm.length_eq
  rw [List.length_append,List.length_append,List.length_finRange] at full
  have rl : r.length = n-(k+d) := by omega
  have U := joint_block a b hs ht (lt.trans ls.symm) u (v++r) nd 1 (by
    intro z hz
    obtain ⟨h,g⟩ := (trace_shared_mem _ _ z).mp hz
    simp [jointCost,h,g])
  have V := joint_block a b hs ht (lt.trans ls.symm) v r (List.nodup_append.mp nd).2.1 (2^d) (by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz <;>
      obtain ⟨h,g⟩ := (trace_diff_mem _ _ z).mp hz <;> simp [jointCost,h,g,d])
  have W := joint_block a b hs ht (lt.trans ls.symm) r [] (by
    simp only [List.append_nil]; exact List.Pairwise.filter _ (List.nodup_finRange _))
    (outsideWords (2^k) (2^d)) (by
      intro z hz
      have H := ((trace_diff_mem _ _ z).mp hz).2
      simp only [u,v,List.mem_append,trace_shared_mem,trace_diff_mem] at H
      simp [jointCost,show z ∉ a.1 by grind,show z ∉ b.1 by grind,ls,d])
  have eq : (fun w => traceSuccess a w ∧ traceSuccess b w) = jointRows a b (u++(v++r)) := by
    funext w
    simp only [traceSuccess,traceRows,jointRows,perm.mem_iff,List.mem_finRange,true_implies,
      forall_and]
  simp only [Nat.one_pow,Nat.one_mul,ls] at U
  rw [ls] at V W
  rw [List.append_nil,event_all (p := jointRows a b []) (by simp [jointRows])] at W
  dsimp only
  rw [eq,show (2^k * 2^d)^n = (2^k * 2^d)^r.length * ((2^k * 2^d)^v.length *
      (2^k * 2^d)^u.length) by rw [← Nat.pow_add (2^k * 2^d),← Nat.pow_add (2^k * 2^d)]; congr 1; omega,
    Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ U) V))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ W)
  rw [vl,rl,Nat.mul_assoc]; exact Nat.le_refl _

end RandomKripke
