import RandomKripke.CompletionMap

/-! Positive upper limit for the five-point image. A placement is counted
as ready before imposing the typical three-point extension property. -/
namespace RandomKripke
variable {n k m c : Nat}

def hasReady (k : Nat) (w : FairWord n) :=
  ∃ a ∈ tracePlacements n k, readyPlacement a w

theorem ready_recurrence (h : CompletionScale n k m c) :
    wordCount n ≤ 1024 * eventCount (n := n) (hasReady k) := by
  let l := tracePlacements n k
  let words := List.finRange (wordCount n)
  let Y := witnessesAt l traceSuccess
  let Z := witnessesAt l readyPlacement
  let A := tally words Y
  let W := wordCount n
  have first : W ≤ 4*A := trace_first_lower n k h.pos h.size
  have second : W*tally words (fun w => (Y w)^2) ≤ 16*A^2 :=
    trace_second_upper h.toTraceScale
  have mean : A ≤ 8*tally words Z := by
    unfold A words Y Z
    rw [witness_first,witness_first,← tally_mul]
    exact tally_mono l (fun _ ha => ready_first h ha)
  have point (w : FairWord n) (_ : w ∈ words) :
      (2*W*(128*A)) * Z w ≤ W^2*(Y w)^2 + (128*A)^2*mark (hasReady k w) := by
    by_cases b : hasReady k w
    · have cmp : Z w ≤ Y w := by
        apply tally_mono
        intro i _
        by_cases hit : readyPlacement i w
        · simp [mark,hit,hit.1]
        simp [mark,hit]
      rw [show mark (hasReady k w) = 1 by simp [mark,b],Nat.mul_one,← Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_left _ cmp)
      apply Nat.le_trans _ (variable_square (W*Y w) (128*A))
      exact Nat.le_of_eq (by ac_rfl)
    have e : Z w ≤ tally l (fun _ => 0) := by
      apply tally_mono
      intro i hi
      have no : ¬ readyPlacement i w := fun hit => b ⟨i,hi,hit⟩
      simp [mark,no]
    rw [tally_const,Nat.mul_zero] at e
    rw [show Z w = 0 by omega,Nat.mul_zero]
    exact Nat.zero_le _
  have upper := tally_mono words point
  rw [tally_mul,tally_add,tally_mul,tally_mul,mark_count] at upper
  have wp : 0 < W := Nat.two_pow_pos _
  have ap : 0 < A := by omega
  have low := Nat.mul_le_mul_left (2*W*(16*A)) mean
  rw [show 2*W*(16*A)*(8*tally words Z) = 2*W*(128*A)*tally words Z by
      rw [show 128 = 16*8 by decide]; ac_rfl,
    show 2*W*(16*A)*A = 2*(16*A^2*W) by rw [Nat.pow_two]; ac_rfl] at low
  have b := Nat.mul_le_mul_left W second
  rw [← Nat.mul_assoc,← Nat.pow_two,Nat.mul_comm W (16*A^2)] at b
  rw [Nat.mul_pow] at upper
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 16 by decide)
    (Nat.pow_pos (n := 2) ap))
  change 16*A^2*W ≤ 16*A^2*(1024*badCount (fun w => ¬ hasReady k w) words)
  rw [← Nat.mul_assoc, Nat.mul_right_comm (16:Nat) (A^2) 1024,show 16*1024 = 128^2 by decide]
  rw [Nat.two_mul] at low
  exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_trans low upper) (Nat.add_le_add_right b _))

theorem completion_scale_exists (N : Nat) :
    ∃ n k m c, N ≤ n ∧ CompletionScale n k m c := by
  suffices ∀ c, N ≤ c → 128*10^5 ≤ c →
      CompletionScale ((512*c^2+512*c^2)*2^(512*c^2+512*c^2))
        (512*c^2+512*c^2) (512*c^2) c by
    let c := max N (128*10^5)
    have a : N ≤ c := Nat.le_max_left _ _
    have b : 128*10^5 ≤ c := Nat.le_max_right _ _
    have cm : c ≤ 512*c^2 := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      (Nat.le_mul_of_pos_left _ (by decide))
    exact ⟨_,_,_,_,Nat.le_trans (Nat.le_trans a cm) (Nat.le_trans
      (Nat.le_add_right (512*c^2) (512*c^2))
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))),this c a b⟩
  intro c _ big
  let m := 512*c^2
  let k := m+m
  have pow := Nat.le_self_pow (by decide : 2 ≠ 0) c
  have cm : c ≤ m := by unfold m; omega
  have hk : 0 < k := by unfold k; omega
  refine ⟨⟨hk,rfl,rfl,?_⟩,by omega,?_,?_⟩
  · have h := geometric_polynomial 1 m 0 5 (by decide)
    rw [Nat.add_zero,Nat.one_pow,Nat.mul_one] at h
    change m^5 ≤ 10^5*2^m at h
    change 8*(m+m)^4 ≤ 2^m
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10^5)
    calc
      _ = 128*10^5*m^4 := by
        rw [← Nat.two_mul,Nat.mul_pow,show 128 = 8*2^4 by decide]; ac_rfl
      _ ≤ m*m^4 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← Nat.pow_succ']; exact h
  · rw [show 4*(8*c)*(8*c) = 256*c^2 by grind]
    omega
  · have h := geometric_polynomial 1 c 0 3 (by decide)
    rw [Nat.add_zero,Nat.one_pow,Nat.mul_one] at h
    change c^3 ≤ 6^3*2^c at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6^3)
    calc
      _ = (6^3*8192)*c^2 := by grind
      _ ≤ c*c^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← Nat.pow_succ']; exact h

/-- In particular the image probability is at least 1/2048 for arbitrarily
large n. The proof does not assert convergence of that probability. -/
theorem mark_five_recurrence (N : Nat) :
    ∃ n ≥ N, wordCount n ≤ 2048 * eventCount
      (fun w => ∃ f, mapsOnto (fairRows n w) markFive f) := by
  obtain ⟨M,small⟩ := fair_signed_extensions 3 2048 (by decide)
  obtain ⟨n,k,m,c,hn,h⟩ := completion_scale_exists (max M N)
  have high := ready_recurrence h
  have low := small n (by omega)
  have hk : 2 ≤ k := by have := h.pos; have := h.even; omega
  let bad := fun w => ¬ extendsUpTo (fairRows n w) 3
  let target := fun w => ∃ f, mapsOnto (fairRows n w) markFive f
  have cover (w : FairWord n) (r : hasReady k w) : bad w ∨ target w := by
    by_cases ext : extendsUpTo (fairRows n w) 3
    · obtain ⟨a,ha,ready⟩ := r
      exact Or.inr ⟨_,ready_image hk ha ready ext⟩
    exact Or.inl ext
  have u := Nat.le_trans (event_mono cover) (event_union bad target)
  have eq : eventCount bad = fairFailures (fun _ R => extendsUpTo R 3) n := by
    simp [bad,eventCount,fairFailures]
  rw [← eq] at low
  refine ⟨n,by omega,?_⟩
  change wordCount n ≤ 2048 * eventCount target
  change 2048 * eventCount bad < wordCount n at low
  omega

theorem mark_five_positive : positiveImage markFive := by
  intro zero
  obtain ⟨N,h⟩ := zero 2048 (by decide)
  obtain ⟨n,hn,u⟩ := mark_five_recurrence N
  exact Nat.not_lt.mpr u (h n hn)

theorem mark_five_theory : validatesTheory markFive fairFormula :=
  (positive_image_iff _ (by decide)).mp mark_five_positive

theorem copies_via_mark_five : ¬ ∃ i, interpolates twoCopies markConclusion i :=
  copies_no_interpolant mark_five_positive

end RandomKripke
