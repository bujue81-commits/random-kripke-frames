import RandomKripke.CrossRule
import RandomKripke.SingletonSizes

/-! Ordered pairs of possibly overlapping subsets. Count the forbidden
rectangles once and expose exterior rows on fresh coordinates. -/
namespace RandomKripke
variable {n : Nat} {A B : VertexSet n}

def crossEdges (A B : VertexSet n) :=
  grid A B ++ grid (traceDiff B A) A ++ grid (traceShared B A) (traceDiff A B)

def crossOuter (A B : VertexSet n) :=
  traceDiff (List.finRange n) (A ++ traceDiff B A)

def crossRows (A B l : VertexSet n) (w : FairWord n) :=
  absent (crossEdges A B) w ∧ ∀ i ∈ l, ¬ missesRow i A w ∧ ¬ missesRow i B w

def crossEvent (A B : VertexSet n) := crossRows A B (crossOuter A B)

theorem cross_edge_mem (A B : VertexSet n) (i j : Fin n) :
    (i,j) ∈ crossEdges A B ↔ (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) := by
  simp only [crossEdges,List.mem_append,grid_mem,trace_diff_mem,trace_shared_mem]
  grind

theorem cross_edge_simple (ha : A.Nodup) (hb : B.Nodup) : (crossEdges A B).Nodup := by
  have na : (traceDiff A B).Nodup := List.Pairwise.filter _ ha
  have nb : (traceDiff B A).Nodup := List.Pairwise.filter _ hb
  have ns : (traceShared B A).Nodup := List.Pairwise.filter _ hb
  rw [crossEdges,List.nodup_append,List.nodup_append]
  refine ⟨⟨grid_nodup ha hb,grid_nodup nb ha,?_⟩,grid_nodup ns na,?_⟩ <;>
    simp only [List.mem_append,grid_mem,trace_diff_mem,trace_shared_mem] <;> grind

theorem cross_outer_mem (A B : VertexSet n) (i : Fin n) :
    i ∈ crossOuter A B ↔ i ∉ A ∧ i ∉ B := by
  simp [crossOuter,trace_diff_mem,List.mem_finRange]
  grind

theorem cross_union_simple (ha : A.Nodup) (hb : B.Nodup) :
    (A ++ traceDiff B A).Nodup :=
  List.nodup_append.mpr ⟨ha,List.Pairwise.filter _ hb,
    fun _ hx _ hy e => ((trace_diff_mem _ _ _).mp hy).2 (e ▸ hx)⟩

theorem cross_lengths (ha : A.Nodup) (hb : B.Nodup) :
    (traceShared B A).length + (traceDiff A B).length = A.length ∧
    A.length + (traceDiff B A).length + (crossOuter A B).length = n := by
  have h := (List.perm_ext_iff_of_nodup
    (show (traceShared B A).Nodup from List.Pairwise.filter _ hb)
    (show (traceShared A B).Nodup from List.Pairwise.filter _ ha)).mpr
    (fun _ => by simp only [trace_shared_mem,and_comm])
  refine ⟨by rw [h.length_eq,trace_partition_length],?_⟩
  have eq := trace_partition_length (List.finRange n) (A ++ traceDiff B A)
  have sz : (traceShared (List.finRange n) (A ++ traceDiff B A)).length =
      (A ++ traceDiff B A).length := matched_length _ (cross_union_simple ha hb)
  rw [sz,List.length_append,List.length_finRange] at eq
  exact eq

abbrev hitWords (a : Nat) := 2^a-1

theorem cross_both_hits (ha : A.Nodup) (hb : B.Nodup)
    (i : Fin n) (p : FairWord n → Prop) (fresh : ∀ l, untouched p i l) :
    (2^A.length*2^B.length) * eventCount (fun w =>
      p w ∧ ¬ missesRow i A w ∧ ¬ missesRow i B w) ≤
      (hitWords A.length * hitWords B.length + 2^(traceShared B A).length) * eventCount p := by
  let z := (traceShared B A).length
  have share : (2^A.length*2^B.length) * eventCount (fun w =>
      p w ∧ missesRow i A w ∧ missesRow i B w) ≤ 2^z * eventCount p := by
    have eq : 2^A.length*2^B.length = 2^z * 2^(A ++ traceDiff B A).length := by
      rw [← Nat.pow_add,← Nat.pow_add,List.length_append]
      have := trace_partition_length B A
      unfold z
      congr 1
      omega
    rw [eq,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.le_of_eq (single_row_count p i _ (cross_union_simple ha hb) (fresh _)))
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨hp,u,v⟩
    exact ⟨hp,fun j hj => (List.mem_append.mp hj).elim (u j)
      (fun e => v j ((trace_diff_mem _ _ j).mp e).1)⟩
  let X := eventCount p
  have eq : 2^A.length*2^B.length * X + X =
      (hitWords A.length*hitWords B.length) * X + 2^A.length*X + 2^B.length*X := by
    have a : 2^A.length = hitWords A.length + 1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
    have b : 2^B.length = hitWords B.length + 1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
    rw [a,b]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  have e := congrArg (fun c => (2^A.length*2^B.length)*c)
    (event_both_avoid p (missesRow i A) (missesRow i B))
  simp only [Nat.mul_add] at e
  have u := congrArg (fun q => 2^B.length*q) (single_row_count p i A ha (fresh _))
  have v := congrArg (fun q => 2^A.length*q) (single_row_count p i B hb (fresh _))
  rw [← Nat.mul_assoc,Nat.mul_comm (2^B.length)] at u
  rw [← Nat.mul_assoc] at v
  rw [Nat.add_mul]
  unfold X at eq
  unfold z at share
  omega

theorem cross_rows_count (ha : A.Nodup) (hb : B.Nodup) (D T : Nat)
    (one : ∀ (i : Fin n) (p : FairWord n → Prop), (∀ l, untouched p i l) →
      D * eventCount (fun w => p w ∧ ¬ missesRow i A w ∧ ¬ missesRow i B w) ≤ T * eventCount p) :
    2^(crossEdges A B).length * D^(crossOuter A B).length * eventCount (crossEvent A B) ≤
      T^(crossOuter A B).length * wordCount n := by
  have aux (l : VertexSet n) (nd : l.Nodup) (mem : l ⊆ crossOuter A B) :
      2^(crossEdges A B).length * D^l.length * eventCount (crossRows A B l) ≤
        T^l.length * wordCount n := by
    induction l with
    | nil =>
      rw [show crossRows A B [] = absent (crossEdges A B) by funext; simp [crossRows]]
      simp only [List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.mul_one,
        absent_count _ (cross_edge_simple ha hb),Nat.le_refl]
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
      obtain ⟨ma,mb⟩ := (cross_outer_mem A B i).mp (mem List.mem_cons_self)
      have fresh (s) : untouched (crossRows A B l) i s := by
        intro j _ w
        refine and_congr (absent_stable _ i j (by simp [cross_edge_mem,ma,mb]) w) ?_
        apply forall_congr'
        intro x
        by_cases hx : x ∈ l
        · have ne : i ≠ x := by grind
          simp only [miss_stable (Or.inl ne)]
        simp [hx]
      have eq : crossRows A B (i::l) = fun w => crossRows A B l w ∧
          ¬ missesRow i A w ∧ ¬ missesRow i B w := by
        funext w
        simp only [crossRows,List.forall_mem_cons]
        grind
      have u := ih hl (fun _ h => mem (List.mem_cons_of_mem _ h))
      rw [eq,List.length_cons,Nat.pow_succ D,Nat.pow_succ',← Nat.mul_assoc,
        Nat.mul_assoc _ D,Nat.mul_assoc T]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (one i _ fresh))
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ u
  exact aux _ (List.Pairwise.filter _ (List.nodup_finRange _)) (fun _ h => h)

theorem cross_count_small (ha : A.Nodup) (hb : B.Nodup) :
    2^(crossEdges A B).length * (2^A.length * 2^B.length)^(crossOuter A B).length *
      eventCount (crossEvent A B) ≤
    (hitWords A.length*hitWords B.length+2^(traceShared B A).length)^(crossOuter A B).length *
      wordCount n := cross_rows_count ha hb _ _ (cross_both_hits ha hb)

theorem cross_count_large (ha : A.Nodup) (hb : B.Nodup) :
    2^(crossEdges A B).length * (2^A.length)^(crossOuter A B).length *
      eventCount (crossEvent A B) ≤ (hitWords A.length)^(crossOuter A B).length *
      wordCount n := by
  apply cross_rows_count ha hb
  intro i p fresh
  apply Nat.le_trans _ (Nat.le_of_eq (single_hit_count p i A ha (fresh _)))
  exact Nat.mul_le_mul_left _ (event_mono (fun _ h => ⟨h.1,h.2.1⟩))

end RandomKripke
