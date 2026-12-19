import RandomKripke.SingletonSecond

/-! The asymmetric Craig obstruction via the uncompleted placement event.
The five-point image is not needed here. -/
namespace RandomKripke
open Formula
variable {n k m : Nat}

theorem trace_second_upper (h : TraceScale n k m) :
    wordCount n * tally (List.finRange (wordCount n))
      (fun w => (witnessesAt (tracePlacements n k) traceSuccess w)^2) ≤
    16 * (tally (List.finRange (wordCount n))
      (witnessesAt (tracePlacements n k) traceSuccess))^2 := by
  have b := tally_mono (tracePlacements n k) (fun a ha => joint_all_classes h ha)
  rw [tally_mul,tally_const,trace_placements_length] at b
  rw [witness_second,trace_first_exact]
  apply Nat.le_trans b
  exact Nat.le_of_eq (by unfold jointBudget; simp only [Nat.pow_two]; ac_rfl)

theorem trace_recurrence (h : TraceScale n k m) :
    wordCount n ≤ 16 * fairFailures (fun _ R => allSingletons R) n := by
  let l := tracePlacements n k
  let words := List.finRange (wordCount n)
  let Y := witnessesAt l traceSuccess
  let A := tally words Y
  let W := wordCount n
  let bad := fun w => ¬ allSingletons (fairRows n w)
  have first : W ≤ 4*A := trace_first_lower n k h.pos h.size
  have second : W*tally words (fun w => (Y w)^2) ≤ 16*A^2 := trace_second_upper h
  have point (w : FairWord n) (_ : w ∈ words) :
      (2*W*(16*A)) * Y w ≤ W^2*(Y w)^2 + (16*A)^2*mark (bad w) := by
    by_cases b : bad w
    · rw [show mark (bad w) = 1 by simp [mark,b],Nat.mul_one,← Nat.mul_pow]
      apply Nat.le_trans _ (variable_square (W*Y w) (16*A))
      exact Nat.le_of_eq (by ac_rfl)
    have e : Y w ≤ tally l (fun _ => 0) := by
      apply tally_mono
      intro i hi
      have no : ¬ traceSuccess i w := fun hit => b (trace_success_missing hi hit)
      simp [mark,no]
    rw [tally_const,Nat.mul_zero] at e
    rw [show Y w = 0 by omega,Nat.mul_zero]
    exact Nat.zero_le _
  have upper := tally_mono words point
  rw [tally_mul,tally_add,tally_mul,tally_mul,mark_count] at upper
  have eq : badCount (fun w => ¬ bad w) words = fairFailures (fun _ R => allSingletons R) n := by
    simp [bad,words,fairFailures,wordCount]
  rw [eq] at upper
  have wp : 0 < W := Nat.two_pow_pos _
  have ap : 0 < A := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 16 by decide)
    (Nat.pow_pos (n := 2) ap))
  change 16*A^2*W ≤ _
  have b := Nat.mul_le_mul_left W second
  rw [← Nat.mul_assoc,← Nat.pow_two,Nat.mul_comm W (16*A^2)] at b
  rw [show tally words Y = A by rfl,
    show 2*W*(16*A)*A = 2*(16*A^2*W) by rw [Nat.pow_two]; ac_rfl,
    Nat.mul_pow] at upper
  rw [← Nat.mul_assoc, Nat.mul_right_comm (16:Nat) (A^2) 16,← Nat.pow_two]
  omega

theorem trace_scale_exists (N : Nat) :
    ∃ n k m, N ≤ n ∧ TraceScale n k m := by
  suffices ∀ m, N ≤ m → 128*10^5 ≤ m → TraceScale ((m+m)*2^(m+m)) (m+m) m by
    let m := max N (128*10^5)
    have a : N ≤ m := Nat.le_max_left _ _
    have b : 128*10^5 ≤ m := Nat.le_max_right _ _
    exact ⟨_,_,_,Nat.le_trans a (Nat.le_trans (Nat.le_add_right m m)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))),this m a b⟩
  intro m _ big
  let k := m+m
  have hm : 0 < m := by omega
  have hk : 0 < k := by unfold k; omega
  refine ⟨hk,rfl,rfl,?_⟩
  have h := geometric_polynomial 1 m 0 5 (by decide)
  rw [Nat.add_zero,Nat.one_pow,Nat.mul_one] at h
  change m^5 ≤ 10^5*2^m at h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10^5)
  calc
    _ = 128*10^5*m^4 := by
      rw [← Nat.two_mul,Nat.mul_pow,show 128 = 8*2^4 by decide]; ac_rfl
    _ ≤ m*m^4 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← Nat.pow_succ']; exact h

theorem not_fair_all_singletons : ¬ fairLimit (fun _ R => allSingletons R) := by
  intro limit
  obtain ⟨N,h⟩ := limit 16 (by decide)
  obtain ⟨n,k,m,hn,scale⟩ := trace_scale_exists N
  exact Nat.not_lt.mpr (trace_recurrence scale) (h n hn)

/-- No restriction on the depth of the interpolant or the universal box. -/
theorem copies_no_interpolant_unconditional :
    ¬ ∃ i, interpolates twoCopies markConclusion i :=
  fun h => not_fair_all_singletons (singleton_interpolation_iff.mp h)

theorem asymmetric_craig :
    inFragment false twoCopies ∧ inFragment false markConclusion ∧
    localDepth twoCopies = 1 ∧ localDepth markConclusion = 3 ∧
    (∀ i, sharedLetter twoCopies markConclusion i ↔ i = 0) ∧
    fairFormula (craigArrow twoCopies markConclusion) ∧
    ¬ ∃ i, interpolates twoCopies markConclusion i :=
  ⟨mark_syntax.1,mark_syntax.2.1,mark_syntax.2.2.1,mark_syntax.2.2.2.1,mark_syntax.2.2.2.2,
    mark_valid_unconditional,copies_no_interpolant_unconditional⟩

end RandomKripke
