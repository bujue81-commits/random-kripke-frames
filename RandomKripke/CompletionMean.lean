import RandomKripke.CompletionCount

namespace RandomKripke
variable {n k m c : Nat}

structure CompletionScale (n k m c : Nat) extends TraceScale n k m where
  slack : 0 < c
  wide : 4*(8*c)*(8*c)+8*c ≤ k
  reserve : 8*k ≤ 2^c

def splitPenalty (n k c i : Nat) :=
  splitWords n k i + (if i < k+c then 8*splitWords n k i else 0)

theorem penalty_point (h : CompletionScale n k m c) {a : TracePlacement n}
    (ha : a ∈ tracePlacements n k) {e : VertexSet n} (nd : (a.1++e).Nodup) :
    8*eventCount (failedSplit a e) ≤ splitPenalty n k c e.length := by
  have b := split_count ha nd
  unfold splitPenalty
  split
  next =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [← b]
    exact Nat.mul_le_mul_left _ (event_mono (fun _ u => u.1))
  next large =>
    rw [Nat.add_zero,← b]
    have hn : n*8 ≤ 2^e.length := by
      conv => lhs; rw [h.size,Nat.mul_right_comm,Nat.mul_comm k]
      apply Nat.le_trans (Nat.mul_le_mul_right _ h.reserve)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0 < n := by rw [h.size]; exact Nat.mul_pos h.pos (Nat.two_pow_pos _)
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hn) (split_failure nd)

theorem prefix_penalty (f : Nat → Nat) (b t : Nat) :
    prefixSum (fun i => f i + (if i < b then 8*f i else 0)) t =
      prefixSum f t + 8*prefixSum f (min b t) := by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih =>
    rw [prefixSum,ih,prefixSum.eq_2 f t]
    by_cases e : t < b
    · rw [ite_eq_left e,Nat.min_eq_right e,Nat.min_eq_right (by omega : t ≤ b),prefixSum.eq_2 f t]
      omega
    rw [ite_eq_right e,Nat.min_eq_left (by omega : b ≤ t),Nat.min_eq_left (by omega : b ≤ t+1)]
    omega

theorem penalty_sum (h : CompletionScale n k m c) :
    prefixSum (fun i => subChoices (n-k) i * splitPenalty n k c i) (n-k+1) ≤
      7 * transitionWords n k k := by
  let r := 2^k-2
  let f := binWeight r (n-k)
  let B := 2^((n-k)*n)
  have hp := trace_room_full h.toTraceScale
  have hk := h.pos
  have eq : r+1 = 2^k-1 := by unfold r; omega
  have N : n-k = k*(r+1) := by rw [eq,Nat.mul_sub,Nat.mul_one,← h.size]
  have e : (fun i => subChoices (n-k) i * splitPenalty n k c i) =
      fun i => B*(f i + (if i < k+c then 8*f i else 0)) := by
    funext i
    unfold splitPenalty splitWords B f binWeight r
    split <;> simp only [Nat.mul_add,Nat.add_zero] <;> ac_rfl
  have small := bin_below_threshold r (n-k) k c (by unfold r; omega) N h.slack h.wide
  have wide := h.wide
  have hc : c ≤ k := by omega
  have many : 3*k ≤ n := by rw [h.size,Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)
  rw [e,prefix_scale,prefix_penalty,Nat.min_eq_left (by omega : k+c ≤ n-k+1)]
  unfold f
  rw [bin_mass,transitionWords,Nat.mul_left_comm 7]
  rw [eq] at small ⊢
  exact Nat.mul_le_mul_left _ (by omega)

theorem sublists_sub {α : Type} {l u : List α} (mem : u ∈ subLists l) : u.Sublist l := by
  induction l generalizing u with
  | nil => simp [subLists] at mem; simp [mem]
  | cons x l ih =>
    rw [subLists,List.mem_append] at mem
    rcases mem with h|h
    · exact (ih h).cons _
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact (ih hs).cons_cons _

/-- S is independent, no outside row hits S just at the mark, and
every source sees an exterior vertex blank on S. -/
def readyPlacement (a : TracePlacement n) (w : FairWord n) :=
  traceSuccess a w ∧ ∀ z, ∃ u, u ∉ a.1 ∧ missesRow u a.1 w ∧ fairRows n w z u

theorem ready_first (h : CompletionScale n k m c) {a : TracePlacement n}
    (ha : a ∈ tracePlacements n k) :
    eventCount (traceSuccess a) ≤ 8*eventCount (readyPlacement a) := by
  classical
  obtain ⟨hs,len,_⟩ := trace_placement_mem ha
  obtain ⟨l,nd,ll,mem⟩ := complement_list a.1 hs
  have b := event_many (subLists l) (failedSplit a) 8 1
    (fun e => splitPenalty n k c e.length) (by
      intro e he
      have sub := sublists_sub he
      rw [Nat.one_mul]
      apply penalty_point h ha
      exact List.nodup_append.mpr ⟨hs,sub.nodup nd,fun v hv u hu eq =>
        (mem u).mp (sub.mem hu) (eq ▸ hv)⟩)
  rw [Nat.one_mul,sublist_weights,ll,len] at b
  have fail (w) (p : traceSuccess a w ∧ ¬ readyPlacement a w) :
      ∃ e ∈ subLists l, failedSplit a e w := by
    let e := l.filter (fun u => decide (missesRow u a.1 w))
    have iffE (u) : u ∈ e ↔ u ∉ a.1 ∧ missesRow u a.1 w := by simp [e,mem]
    refine ⟨e,filtered_choice _ _,?_,?_⟩
    · intro z hz
      have u := p.1 z hz
      by_cases g : z ∈ a.1
      · simpa [g,traceRow] using u
      have ht : ¬ traceWord a.1 z a.2 w := by simpa [traceRow,g] using u
      by_cases r : missesRow z a.1 w <;> simp [g,r,iffE,coreRow,ht]
    · intro cover
      apply p.2
      refine ⟨p.1,fun z => ?_⟩
      obtain ⟨u,hu,edge⟩ := cover z
      exact ⟨u,((iffE u).mp hu).1,((iffE u).mp hu).2,edge⟩
  have t := Nat.le_trans (Nat.mul_le_mul_left 8 (event_mono fail)) (Nat.le_trans b (penalty_sum h))
  rw [← trace_success_count ha] at t
  have u := event_split (traceSuccess a) (readyPlacement a)
  have e : (fun w => traceSuccess a w ∧ readyPlacement a w) = readyPlacement a :=
    funext (fun _ => propext ⟨And.right,fun v => ⟨v.1,v⟩⟩)
  rw [e] at u
  omega

end RandomKripke
