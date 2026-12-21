import RandomKripke.LooseCycleCount
import RandomKripke.LogOperands

/-! The two-cycle exclusion still holds when any row may miss both sets.
An extension property first forces both sets to be large. -/
namespace RandomKripke

def loosePair {X : Type} (R : X → X → Prop) (P Q : X → Prop) :=
  (∃ x, P x) ∧ (∃ x, Q x) ∧ (∀ x, ¬ (P x ∧ Q x)) ∧
  (∀ x, P x → ¬ reaches R Q x) ∧ (∀ x, Q x → ¬ reaches R P x) ∧
  ∀ x, ¬ P x → ¬ Q x → (reaches R P x ↔ reaches R Q x)

variable {n : Nat} {R : Fin n → Fin n → Prop} {P Q : Fin n → Prop}

theorem loose_large (reg : logRegular 1 n R) (pair : loosePair R P Q) :
    fanWidth 1 n ≤ (pointsOf P).length + 1 := by
  obtain ⟨⟨a,pa⟩,⟨b,qb⟩,dis,cross,_,both⟩ := pair
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,_,inz,out⟩ := fan_request reg.2.2.1 reg.2.1 [a] (b::pointsOf P)
    (by simp) (by simp; omega) (fun x => x = b)
  have hit : reaches R Q z := ⟨b,(out b (by simp)).mpr rfl,qb⟩
  have pz : ¬ P z := fun h => cross z h hit
  have qz : ¬ Q z := fun h => cross a pa ⟨z,inz a (by simp),h⟩
  obtain ⟨x,e,px⟩ := (both z pz qz).mpr hit
  have eq := (out x (List.mem_cons_of_mem _ (points_mem.mpr px))).mp e
  exact dis x ⟨px,eq.symm ▸ qb⟩

def looseEnough (n a b : Nat) :=
  2*a ≤ 2^a-1 ∧ 2*b ≤ 2^b-1 ∧ 2*n ≤ (2^a-1)*(2^b-1)

theorem loose_space {a b : Nat} (hn : 2^(2^10) ≤ n)
    (ha : fanWidth 1 n ≤ a+1) (hb : fanWidth 1 n ≤ b+1) :
    looseEnough n a b := by
  have lo := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have side := (Nat.le_log2 (by omega : n.log2 ≠ 0)).mpr lo
  let t := n.log2.log2
  have hs := Nat.le_trans (square_le_power t (by unfold t; omega))
    ((Nat.le_log2 (by omega : n.log2 ≠ 0)).mp (Nat.le_refl _))
  have hp := Nat.mul_le_mul_right t (show 10 ≤ t by unfold t; omega)
  unfold fanWidth at ha hb
  unfold t at hs hp
  have aux (x : Nat) (hx : 4 ≤ x) : 2*x ≤ 2^x-1 ∧ 2^(x-1) ≤ 2^x-1 := by
    have := square_le_power x hx
    have := Nat.mul_le_mul_right x hx
    have := Nat.two_pow_pos (x-1)
    have : 2^(x-1)*2 = 2^x := by rw [← Nat.pow_succ,show (x-1).succ = x by omega]
    omega
  obtain ⟨pa,qa⟩ := aux a (by omega)
  obtain ⟨pb,qb⟩ := aux b (by omega)
  refine ⟨pa,pb,Nat.le_trans ?_ (Nat.mul_le_mul qa qb)⟩
  rw [← Nat.pow_add,Nat.mul_comm 2 n]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def looseWitness (S : Fin 2 → VertexSet n) (w : FairWord n) :=
  DisjointFibres S ∧ looseEnough n (S 0).length (S 1).length ∧ ∀ x, loosePermit (S 0) (S 1) x w

theorem loose_witness_compare (S : Fin 2 → VertexSet n) :
    eventCount (looseWitness S) ≤ 8 * eventCount (cycleWitness S) := by
  by_cases h : DisjointFibres S ∧ looseEnough n (S 0).length (S 1).length
  · obtain ⟨hs,a,b,c⟩ := h
    have cmp := loose_compare (hs.nd 0) (hs.nd 1) (hs.disjoint 1 0 (by decide)) a b c
    apply Nat.le_trans (event_mono (fun _ hw => hw.2.2)) (Nat.le_trans cmp _)
    apply Nat.mul_le_mul_left
    apply event_mono
    intro w hw
    refine ⟨hs,?_⟩
    intro i _ x
    have ix : i = 0 ∨ i = 1 := by omega
    rcases ix with rfl|rfl
    · exact (hw x).2
    exact (hw x).1
  rw [event_none (p := looseWitness S) (fun _ hw => h ⟨hw.1,hw.2.1⟩)]
  exact Nat.zero_le _

theorem loose_realize {w : FairWord n} (hn : 2^(2^10) ≤ n)
    (reg : logRegular 1 n (fairRows n w)) (pair : loosePair (fairRows n w) P Q) :
    ∃ S : Fin 2 → VertexSet n, (∀ i ∈ List.finRange 2, S i ∈ subLists (List.finRange n)) ∧
      looseWitness S w := by
  let S := fun i : Fin 2 => if i = 0 then pointsOf P else pointsOf Q
  have sz := loose_large reg pair
  obtain ⟨⟨a,pa⟩,⟨b,qb⟩,dis,c,d,both⟩ := pair
  have rev : loosePair (fairRows n w) Q P :=
    ⟨⟨b,qb⟩,⟨a,pa⟩,fun x h => dis x h.symm,d,c,fun x y z => (both x z y).symm⟩
  have mem (i : Fin 2) (x : Fin n) : x ∈ S i ↔ if i = 0 then P x else Q x := by
    unfold S
    split <;> exact points_mem
  have sub (T : Fin n → Prop) : pointsOf T ∈ subLists (List.finRange n) := filtered_choice _ _
  refine ⟨S,?_,⟨?_,?_,?_⟩,loose_space hn sz (loose_large reg rev),?_⟩
  · intro i _
    unfold S
    split <;> exact sub _
  · intro i
    unfold S
    split <;> exact points_nodup _
  · intro i
    unfold S
    split
    · exact List.length_pos_of_mem (points_mem.mpr pa)
    exact List.length_pos_of_mem (points_mem.mpr qb)
  · intro i j ne x p q
    rw [mem] at p q
    split at p <;> split at q <;> first | exact dis x ⟨p,q⟩ | exact dis x ⟨q,p⟩ | omega
  intro x
  have miss (T : Fin n → Prop) : missesRow x (pointsOf T) w ↔ ¬ reaches (fairRows n w) T x := by
    simp [missesRow,points_mem,reaches]
    grind
  change loosePermit (pointsOf P) (pointsOf Q) x w
  simp only [loosePermit,looseRow,points_mem,miss]
  specialize both x
  specialize dis x
  specialize c x
  specialize d x
  grind

def looseFound (w : FairWord n) :=
  ∃ S : Fin 2 → VertexSet n, (∀ i ∈ List.finRange 2, S i ∈ subLists (List.finRange n)) ∧
    looseWitness S w

theorem loose_count (n D : Nat) (hd : 1 ≤ D)
    (hn : (4*D*D+2*D)*2^(4*D*D+2*D) ≤ n) :
    D^2 * eventCount (looseFound (n := n)) ≤ 192^2 * (8 * wordCount n) := by
  obtain ⟨t,ht,tn,lo,hi⟩ := scale_exists _ _ hn
  let loose_cost := fun s : VertexSet n => fibreCost n t s.length
  have h := assignment_count (List.finRange 2) (List.nodup_finRange _)
    (subLists (List.finRange n)) ((D*2^n*wordCount n)^2) (8*wordCount n) loose_cost looseWitness
    (by
      intro f g hfg
      rw [show f = g from funext (fun i => hfg i (List.mem_finRange _))]
      exact fun _ hw => hw)
    (by
      intro f
      apply Nat.le_trans (Nat.mul_le_mul_left _ (loose_witness_compare f))
      rw [Nat.mul_left_comm,Nat.mul_assoc 8]
      exact Nat.mul_le_mul_left 8 (witness_bound (by decide) f t D hd ht tn lo hi))
  rw [List.length_finRange] at h
  have h₂ := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fibre_sum n t tn (by omega)) 2))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow 192] at h₂
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.pow_pos (n := 2) (Nat.two_pow_pos n))
      (Nat.pow_pos (n := 2) (Nat.two_pow_pos (n*n))))
  apply Nat.le_trans _ (Nat.le_trans h₂ (Nat.le_of_eq (by unfold wordCount; ac_rfl)))
  exact Nat.le_of_eq (by unfold looseFound wordCount; ac_rfl)

theorem loose_regular_exclusion :
    fairLimit (fun n R => logRegular 1 n R → ¬ ∃ P Q, loosePair R P Q) := by
  intro k _
  let D := 192*(8*k+1)
  let T := 4*D*D+2*D
  refine ⟨T*2^T + 2^(2^10),?_⟩
  intro n hn
  have hc := loose_count n D (by unfold D; omega) (by unfold T at hn; omega)
  unfold D at hc
  rw [Nat.mul_pow,Nat.mul_assoc] at hc
  have eq := Nat.le_of_mul_le_mul_left hc (by decide : 0 < 192^2)
  have hfail : fairFailures (fun n R => logRegular 1 n R → ¬ ∃ P Q, loosePair R P Q) n ≤
      eventCount (looseFound (n := n)) := by
    apply bad_count_mono
    intro w hw reg
    rintro ⟨P,Q,pair⟩
    exact hw (loose_realize (by omega) reg pair)
  have lower := Nat.mul_le_mul_right (eventCount (looseFound (n := n)))
    (Nat.le_self_pow (a := 8*k+1) (by decide : 2 ≠ 0))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at lower
  change _ < wordCount n
  have hp : 0 < wordCount n := Nat.two_pow_pos _
  have := Nat.mul_le_mul_left k hfail
  by_cases zero : eventCount (looseFound (n := n)) = 0
  · rw [zero,Nat.mul_zero] at this
    omega
  omega

theorem fair_no_loose_pair : fairLimit (fun _ R => ¬ ∃ P Q, loosePair R P Q) :=
  fairTypical.mono (P := fun n R => logRegular 1 n R ∧
    (logRegular 1 n R → ¬ ∃ P Q, loosePair R P Q))
    (Q := fun _ R => ¬ ∃ P Q, loosePair R P Q)
    (fairTypical.meet (P := logRegular 1)
      (Q := fun n R => logRegular 1 n R → ¬ ∃ P Q, loosePair R P Q)
      (fair_log_regular 1) loose_regular_exclusion)
    (fun _ _ h => h.2 h.1)

end RandomKripke
