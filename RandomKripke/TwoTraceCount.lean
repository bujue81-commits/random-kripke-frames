import RandomKripke.SignedExtensions
import RandomKripke.TwoTraceWeight

/-! Finite counts for two missing singleton traces. All counts refer to the
whole word of n² independent edge bits, including the diagonal. -/
namespace RandomKripke

variable {n : Nat}

/-- The row of z restricted to s has exactly one hit, at x ∈ s. -/
def traceWord (s : VertexSet n) (z x : Fin n) (w : FairWord n) :=
  ∀ y ∈ s, fairRows n w z y ↔ y = x

theorem trace_word_count (s : VertexSet n) (z x : Fin n) (p : FairWord n → Prop)
    (hs : s.Nodup) (fresh : untouched p z s) :
    2^s.length * eventCount (fun w => p w ∧ traceWord s z x w) = eventCount p := by
  let l := s.map (Prod.mk z)
  have nd : l.Nodup := mapped_nodup s hs _ (by intros; grind)
  have h := matches_count l (fun _ y => y = x) p nd (by
    intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact fresh y hy)
  simpa [l,matchesBits,traceWord] using h

theorem trace_avoid_count (s : VertexSet n) (z x y : Fin n) (p : FairWord n → Prop)
    (hs : s.Nodup) (hx : x ∈ s) (ne : x ≠ y) (fresh : untouched p z s) :
    2^s.length * eventCount (fun w => p w ∧ ¬ traceWord s z x w ∧ ¬ traceWord s z y w) =
      (2^s.length-2)*eventCount p := by
  let A := traceWord s z x
  let B := traceWord s z y
  have ha := trace_word_count s z x p hs fresh
  have hb := trace_word_count s z y p hs fresh
  have e : (fun w => (p w ∧ ¬ A w) ∧ B w) = fun w => p w ∧ B w := by
    funext w
    apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun a => ne ((h.2 x hx).mp ((a x hx).mpr rfl))⟩,h.2⟩⟩
  have h := event_split (fun w => p w ∧ ¬ A w) B
  rw [e,show (fun w => (p w ∧ ¬ A w) ∧ ¬ B w) = (fun w => p w ∧ ¬ A w ∧ ¬ B w)
    by simp [and_assoc]] at h
  have split := event_split p A
  rw [← h] at split
  have t := congrArg (fun a => 2^s.length * a) split
  unfold A B at t
  simp only [Nat.mul_add,ha,hb] at t
  rw [Nat.sub_mul]
  omega

/-- Coincident marks forbid just one word. -/
def traceLoss {n : Nat} (x y : Fin n) := if x = y then 1 else 2

theorem trace_loss_count (s : VertexSet n) (z x y : Fin n) (p : FairWord n → Prop)
    (hs : s.Nodup) (hx : x ∈ s) (fresh : untouched p z s) :
    2^s.length * eventCount (fun w => p w ∧ ¬ traceWord s z x w ∧ ¬ traceWord s z y w) =
      (2^s.length-traceLoss x y)*eventCount p := by
  by_cases ne : x = y
  · subst y
    have h := congrArg (fun a => 2^s.length * a) (event_split p (traceWord s z x))
    rw [Nat.mul_add,trace_word_count s z x p hs fresh] at h
    simp only [and_self,traceLoss,↓reduceIte,Nat.sub_mul,Nat.one_mul]
    omega
  simpa [traceLoss,ne] using trace_avoid_count s z x y p hs hx ne fresh

/-- The rows indexed by s are blank on s. Every other row avoids two words. -/
def traceRow (s : VertexSet n) (x y z : Fin n) (w : FairWord n) :=
  if z ∈ s then missesRow z s w else ¬ traceWord s z x w ∧ ¬ traceWord s z y w

def traceRows (s : VertexSet n) (x y : Fin n) (l : VertexSet n) (w : FairWord n) :=
  ∀ z ∈ l, traceRow s x y z w

theorem trace_rows_count (s : VertexSet n) (x y : Fin n) (l : VertexSet n)
    (hs : s.Nodup) (hx : x ∈ s) (hl : l.Nodup) :
    (2^s.length)^l.length * eventCount (traceRows s x y l) =
      (2^s.length-traceLoss x y)^(l.length-(l.filter (fun z => decide (z ∈ s))).length) * wordCount n := by
  induction l with
  | nil =>
    rw [event_all (p := traceRows s x y []) (by simp [traceRows])]
    simp
  | cons z l ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hl
    have hi := ih nd
    let p := traceRows s x y l
    have fresh : untouched p z s := by
      intro t _ w
      unfold p traceRows
      apply forall_congr'
      intro u
      by_cases hu : u ∈ l
      · have hzu : z ≠ u := by grind
        simp only [traceRow,missesRow,traceWord,flip_edge_other w (Or.inl hzu)]
      · simp [hu]
    have e : traceRows s x y (z::l) = fun w => p w ∧ traceRow s x y z w := by
      funext w
      simp [traceRows,p,and_comm]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,e]
    by_cases hz' : z ∈ s
    · simp only [traceRow,ite_eq_left hz',single_row_count p z s hs fresh,List.filter_cons,
        decide_eq_true hz',↓reduceIte,List.length_cons,Nat.succ_sub_succ]
      exact hi
    · have hle := List.length_filter_le (fun t => decide (t ∈ s)) l
      simp only [traceRow,ite_eq_right hz',trace_loss_count s z x y p hs hx fresh,
        List.filter_cons,decide_eq_false hz',Bool.false_eq_true,↓reduceIte]
      rw [show l.length+1 - (l.filter (fun t => decide (t ∈ s))).length =
        l.length - (l.filter (fun t => decide (t ∈ s))).length + 1 by omega,
        Nat.pow_succ (2^s.length-traceLoss x y),Nat.mul_left_comm]
      unfold p
      rw [hi]
      ac_rfl

def traceWords (n k : Nat) := 2^((n-k)*n) * (2^k-2)^(n-k)

theorem trace_pair_count (s : VertexSet n) (x y : Fin n)
    (hs : s.Nodup) (hx : x ∈ s) (ne : x ≠ y) :
    eventCount (traceRows s x y (List.finRange n)) = traceWords n s.length := by
  have h := trace_rows_count s x y (List.finRange n) hs hx (List.nodup_finRange _)
  rw [traceLoss,ite_eq_right ne] at h
  rw [matched_length _ hs,List.length_finRange,← weight_rescale n s.length (vertices_le s hs)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := n) (Nat.two_pow_pos s.length))
  rw [h,traceWords]
  ac_rfl

def traceWitness (m : Nat) (s : VertexSet n) (w : FairWord n) :=
  m ≤ s.length ∧ s.Nodup ∧ ∃ e ∈ grid s s, e.1 ≠ e.2 ∧ traceRows s e.1 e.2 (List.finRange n) w

def traceCost (n m k : Nat) := if m ≤ k then k*k*traceWords n k else 0

theorem trace_set_bound (m : Nat) (s : VertexSet n) :
    eventCount (traceWitness m s) ≤ traceCost n m s.length := by
  by_cases small : m ≤ s.length ∧ s.Nodup
  · let P := fun e : Fin n × Fin n => fun w =>
      e.1 ≠ e.2 ∧ traceRows s e.1 e.2 (List.finRange n) w
    have h := event_many (grid s s) P 1 1 (fun _ => traceWords n s.length) (by
      intro e he
      rw [Nat.one_mul,Nat.one_mul]
      by_cases ne : e.1 = e.2
      · rw [event_none (p := P e) (by simp [P,ne])]
        exact Nat.zero_le _
      · rw [← trace_pair_count s e.1 e.2 small.2 ((grid_mem _ _ _).mp he).1 ne]
        exact event_mono (fun _ hw => hw.2))
    rw [Nat.one_mul,Nat.one_mul,← tally,tally_const,grid_length] at h
    rw [traceCost,ite_eq_left small.1]
    exact Nat.le_trans (event_mono (fun w (hw : traceWitness m s w) => hw.2.2)) h
  · rw [event_none (p := traceWitness m s) (fun _ h => small ⟨h.1,h.2.1⟩)]
    exact Nat.zero_le _

theorem trace_cost_bound (n m k : Nat) (hm : 1 ≤ m) (hk : k ≤ n) :
    2^(n+1) * (subChoices n k * traceCost n m k) ≤
      wordCount n * (if m ≤ k then 2^(n+1-k)*(k+1)^2 else 0) := by
  unfold traceCost
  split
  next h =>
    have hb := Nat.mul_le_mul_left (2^((n-k)*n)) (two_trace_weight n k (by omega) hk)
    rw [weight_rescale n k hk] at hb
    calc
      _ = (2^((n-k)*n) * (2^k * (subChoices n k * (2^k-2)^(n-k)))) *
          (2^(n+1-k)*(k*k)) := by
        rw [show (2:Nat)^(n+1) = 2^(n+1-k)*2^k by
          rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : k ≤ n+1)]]
        unfold traceWords
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  next => simp

def largeTraceFailure (m : Nat) (w : FairWord n) :=
  ∃ s ∈ subLists (List.finRange n), traceWitness m s w

/-- Union bound on all sets of size at least m, allowing ordered pairs
and using the extra exponent n+1 so tail_step also applies at k=n. -/
theorem large_trace_bound (n m : Nat) (hm : 1 ≤ m) :
    2^(n+1) * eventCount (n := n) (largeTraceFailure m) ≤
      wordCount n * decayTail (n+1) m := by
  have h := event_many (subLists (List.finRange n)) (traceWitness m) 1 1
    (fun s => traceCost n m s.length) (by
      intro s _
      rw [Nat.one_mul,Nat.one_mul]
      exact trace_set_bound m s)
  rw [Nat.one_mul,Nat.one_mul,sublist_weights,List.length_finRange] at h
  let f := fun k => if m ≤ k then 2^(n+1-k)*(k+1)^2 else 0
  have ht (r : Nat) (hr : r ≤ n+1) :
      prefixSum f r + decayTail (n+1) (max m r) = decayTail (n+1) m := by
    induction r with
    | zero => simp [prefixSum]
    | succ r ih =>
      have hi := ih (by omega)
      rw [prefixSum,Nat.add_assoc]
      by_cases hmr : m ≤ r
      · rw [Nat.max_eq_right hmr] at hi
        rw [Nat.max_eq_right (show m ≤ r+1 by omega),show f r = _ from ite_eq_left hmr,
          tail_step (show r < n+1 by omega)]
        exact hi
      · simp only [f,ite_eq_right hmr,Nat.zero_add,Nat.max_eq_left (show r+1 ≤ m by omega)]
        rwa [Nat.max_eq_left (by omega : r ≤ m)] at hi
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← prefix_scale]
  apply Nat.le_trans (prefix_mono (g := fun k => wordCount n * f k) _
    (fun k hk => trace_cost_bound n m k hm (by omega)))
  rw [prefix_scale]
  exact Nat.mul_le_mul_left _ (by have := ht (n+1) (Nat.le_refl _); omega)

end RandomKripke
