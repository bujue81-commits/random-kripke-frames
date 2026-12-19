import RandomKripke.TwoTraceCount
import RandomKripke.MultiplicityBridge

/-! Small sets have all traces by the extension property. On the remaining
sets, the two forbidden words pay for the union over all sizes. -/
namespace RandomKripke

theorem trace_cutoff (k : Nat) :
    ∃ m, 1 ≤ m ∧ k*(2*m*m + 8*m + 12) ≤ 2^m := by
  let m := k*12*512+1
  refine ⟨m,by unfold m; omega,?_⟩
  have h := geometric_polynomial 1 m 1 3 (by decide)
  rw [Nat.one_pow,Nat.mul_one] at h
  change (m+1)^3 ≤ 512*2^m at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (512:Nat) by decide)
  calc
    _ ≤ 512*(k*(12*(m+1)^2)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      rw [Nat.pow_two]
      grind
    _ = k*12*512*(m+1)^2 := by ac_rfl
    _ ≤ (m+1)*(m+1)^2 := Nat.mul_le_mul_right _ (by unfold m; omega)
    _ ≤ _ := by rw [← Nat.pow_succ']; exact h

theorem trace_dichotomy {n m : Nat} {w : FairWord n}
    (ext : extendsUpTo (fairRows n w) m) (good : ¬ largeTraceFailure m w) :
    twoTraceProperty (fairRows n w) := by
  classical
  intro S ind x y hx hy ne
  let s := (List.finRange n).filter (fun z => decide (S z))
  have nd : s.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have mem (z) : z ∈ s ↔ S z := by simp [s,List.mem_finRange]
  by_cases small : s.length ≤ m
  · obtain ⟨z,_,_,h⟩ := ext s nd small (fun _ => False) (fun u => u = x) False
    exact Or.inl ⟨z,(h x ((mem x).mpr hx)).2.mpr rfl,
      fun u hu => (h u ((mem u).mpr hu)).2.mp⟩
  apply Classical.byContradiction
  intro bad
  apply good
  refine ⟨s,filtered_choice _ _,by omega,nd,(x,y),
    (grid_mem s s _).mpr ⟨(mem x).mpr hx,(mem y).mpr hy⟩,ne,?_⟩
  intro z _
  have realize (t) (ht : S t) (h : traceWord s z t w) :
      singletonTrace (fairRows n w) S t :=
    ⟨z,(h t ((mem t).mpr ht)).mpr rfl,fun u hu => (h u ((mem u).mpr hu)).mp⟩
  change traceRow s x y z w
  unfold traceRow
  split
  next hz => exact fun u hu => ind z u ((mem z).mp hz) ((mem u).mp hu)
  next => exact ⟨fun h => bad (Or.inl (realize x hx h)),fun h => bad (Or.inr (realize y hy h))⟩

theorem fair_two_trace : fairLimit (fun _ R => twoTraceProperty R) := by
  intro k hk
  obtain ⟨m,hm,cut⟩ := trace_cutoff (k+k)
  obtain ⟨N,hN⟩ := fair_signed_extensions m (k+k) (by omega)
  refine ⟨max m N,?_⟩
  intro n hn
  have mn : m ≤ n+1 := by omega
  have hs := hN n (by omega)
  let big := eventCount (n := n) (largeTraceFailure m)
  have ht : (k+k)*big ≤ wordCount n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n+1))
    calc
      _ = (k+k)*(2^(n+1)*big) := by ac_rfl
      _ ≤ (k+k)*(wordCount n * decayTail (n+1) m) :=
        Nat.mul_le_mul_left _ (large_trace_bound n m hm)
      _ = 2^(n+1-m)*((k+k)*(2*m*m+8*m+12))*wordCount n := by
        unfold decayTail
        ac_rfl
      _ ≤ 2^(n+1-m)*2^m*wordCount n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cut)
      _ = _ := by rw [← Nat.pow_add,Nat.sub_add_cancel mn]
  have hu : fairFailures (fun _ R => twoTraceProperty R) n ≤
      fairFailures (fun _ R => extendsUpTo R m) n + big := by
    apply Nat.le_trans _ (bad_count_union (fun w => extendsUpTo (fairRows n w) m)
      (fun w => ¬ largeTraceFailure m w) (List.finRange (wordCount n)))
    exact bad_count_mono (fun w h => trace_dichotomy h.1 h.2) _
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hu)
  rw [Nat.mul_add]
  rw [Nat.add_mul] at hs ht
  unfold wordCount at ht
  omega

/-- The depth (1,3) implication is valid almost surely, without a trace premise. -/
theorem mark_valid_unconditional : fairFormula (craigArrow twoCopies markConclusion) :=
  mark_valid fair_two_trace

end RandomKripke
