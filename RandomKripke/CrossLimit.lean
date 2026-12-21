import RandomKripke.CrossSum

/-! No cross-absent pair with full exterior hits, even with overlap. -/
namespace RandomKripke
open ProfileRules
variable {n : Nat} {R : Fin n → Fin n → Prop} {P Q : Fin n → Prop}

theorem cross_subset_list {α : Type} {l s : List α} (h : s.Sublist l) :
    s ∈ traceSubsets l s.length := by
  induction h with
  | slnil => simp [traceSubsets]
  | @cons s l a h ih =>
    cases s with
    | nil => simp [traceSubsets]
    | cons x u => exact List.mem_append_right _ ih
  | cons_cons a _ ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem cross_swap (pair : crossPair R P Q) : crossPair R Q P :=
  ⟨pair.2.1,pair.1,pair.2.2.2.1,pair.2.2.1,
    fun i a b => (pair.2.2.2.2 i b a).symm⟩

theorem cross_lower (reg : logRegular 1 n R) (pair : crossPair R P Q)
    (v : Fin n) (qv : Q v) (pv : ¬ P v) :
    fanWidth 1 n ≤ (pointsOf P).length + 1 := by
  obtain ⟨⟨u,pu⟩,_,off,_,ext⟩ := pair
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,_,inz,out⟩ := fan_request reg.2.2.1 reg.2.1 [u] (v::pointsOf P)
    (by simp) (by simp; omega) (fun x => x = v)
  have pz : ¬ P z := fun h => off z h ⟨v,(out v (by simp)).mpr rfl,qv⟩
  have qz : ¬ Q z := fun h => off u pu ⟨z,inz u (by simp),h⟩
  obtain ⟨x,e,px⟩ := (ext z pz qz).1
  have eq := (out x (List.mem_cons_of_mem _ (points_mem.mpr px))).mp e
  exact pv (eq ▸ px)

theorem cross_event_of_pair {w : FairWord n} (pair : crossPair (fairRows n w) P Q) :
    crossEvent (pointsOf P) (pointsOf Q) w := by
  obtain ⟨_,_,a,b,both⟩ := pair
  constructor
  · rintro ⟨i,j⟩ edge e
    simp only [cross_edge_mem,points_mem] at edge
    rcases edge with ⟨u,v⟩|⟨u,v⟩
    · exact a i u ⟨j,e,v⟩
    exact b i u ⟨j,e,v⟩
  intro i hi
  simp only [cross_outer_mem,points_mem] at hi
  obtain ⟨⟨u,eu,pu⟩,⟨v,ev,qv⟩⟩ := both i hi.1 hi.2
  exact ⟨fun miss => miss u (points_mem.mpr pu) eu,fun miss => miss v (points_mem.mpr qv) ev⟩

def crossRegular : LabelledEvent := fun n R =>
  logRegular 1 n R ∧ ¬ missedCycle R 1 ∧ ¬ ∃ P Q, loosePair R P Q

theorem fair_cross_regular : fairLimit crossRegular :=
  fairTypical.meet (P := logRegular 1)
    (Q := fun _ R => ¬ missedCycle R 1 ∧ ¬ ∃ P Q, loosePair R P Q)
    (fair_log_regular 1) (fairTypical.meet (P := fun _ R => ¬ missedCycle R 1)
      (Q := fun _ R => ¬ ∃ P Q, loosePair R P Q) (fair_missed_cycle 1 (by decide))
      fair_no_loose_pair)

theorem cross_found {w : FairWord n} (reg : crossRegular n (fairRows n w))
    (pair : crossPair (fairRows n w) P Q) (le : (pointsOf P).length ≤ (pointsOf Q).length) :
    crossFound n w := by
  let A := pointsOf P
  let B := pointsOf Q
  have na : A.Nodup := points_nodup _
  have nb : B.Nodup := points_nodup _
  have an := vertices_le _ na
  have bn := vertices_le _ nb
  have ax := (cross_lengths na nb).1
  have by' := trace_partition_length B A
  change A.length ≤ B.length at le
  have z : 0 < (traceShared B A).length := by
    apply Nat.lt_of_not_ge
    intro zero
    apply reg.2.2
    refine ⟨P,Q,pair.1,pair.2.1,?_,pair.2.2.1,pair.2.2.2.1,?_⟩
    · rintro x ⟨p,q⟩
      have pos := List.length_pos_of_mem ((trace_shared_mem B A x).mpr
        ⟨points_mem.mpr q,points_mem.mpr p⟩)
      omega
    intro x p q
    obtain ⟨u,v⟩ := pair.2.2.2.2 x p q
    exact ⟨fun _ => v,fun _ => u⟩
  have y : 0 < (traceDiff B A).length := by
    apply Nat.lt_of_not_ge
    intro zero
    have pq : P = Q := by
      funext x
      apply propext
      constructor
      · intro p
        apply Classical.byContradiction
        intro q
        have pos := List.length_pos_of_mem ((trace_diff_mem A B x).mpr
          ⟨points_mem.mpr p,fun h => q (points_mem.mp h)⟩)
        omega
      intro q
      apply Classical.byContradiction
      intro p
      have pos := List.length_pos_of_mem ((trace_diff_mem B A x).mpr
        ⟨points_mem.mpr q,fun h => p (points_mem.mp h)⟩)
      omega
    rw [← pq] at pair
    apply reg.2.1
    refine ⟨fun _ => P,fun _ => pair.1,fun i j ne => False.elim (ne (Subsingleton.elim i j)),?_⟩
    intro _ x
    exact ⟨pair.2.2.1 x,fun miss => Classical.byContradiction
      (fun p => miss (pair.2.2.2.2 x p p).1)⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos y
  obtain ⟨qv,pv⟩ := (trace_diff_mem B A v).mp hv
  have low := cross_lower reg.1 pair v (points_mem.mp qv) (fun p => pv (points_mem.mpr p))
  refine ⟨A.length,by omega,an,low,(traceShared B A).length,List.mem_range.mpr (by omega),
    z,(traceDiff B A).length,y,by omega,by omega,A,cross_subset_list List.filter_sublist,
    B,?_,cross_event_of_pair pair⟩
  refine List.mem_filter.mpr ⟨?_,by simp⟩
  rw [by']
  exact cross_subset_list List.filter_sublist

theorem cross_regular_exclusion : fairLimit (fun n R =>
    crossRegular n R → ¬ ∃ P Q, crossPair R P Q) := by
  intro k _
  refine ⟨2^(2^(40+(k+1))),?_⟩
  intro n hn
  have count := cross_found_count (D := k+1) hn
  have hfail : fairFailures (fun n R => crossRegular n R → ¬ ∃ P Q, crossPair R P Q) n ≤
      eventCount (crossFound n) := by
    apply bad_count_mono
    intro w hw reg
    rintro ⟨P,Q,pair⟩
    rcases Nat.le_total (pointsOf P).length (pointsOf Q).length with le|le
    · exact hw (cross_found reg pair le)
    exact hw (cross_found reg (cross_swap pair) le)
  have := Nat.mul_le_mul_left k hfail
  change _ < wordCount n
  have hp : 0 < wordCount n := Nat.two_pow_pos _
  rw [Nat.succ_mul] at count
  by_cases zero : eventCount (crossFound n) = 0
  · rw [zero,Nat.mul_zero] at this
    omega
  omega

theorem fair_no_cross_pair : fairLimit (fun _ R => ¬ ∃ P Q, crossPair R P Q) :=
  fairTypical.mono (P := fun n R => crossRegular n R ∧
    (crossRegular n R → ¬ ∃ P Q, crossPair R P Q))
    (Q := fun _ R => ¬ ∃ P Q, crossPair R P Q)
    (fairTypical.meet (P := crossRegular)
      (Q := fun n R => crossRegular n R → ¬ ∃ P Q, crossPair R P Q)
      fair_cross_regular cross_regular_exclusion)
    (fun _ _ h => h.2 h.1)

end RandomKripke
