import RandomKripke.ShadowFrame
import RandomKripke.LogOperands

/-! Independent attempts to realize an exterior label while keeping all
negative core requirements. Every attempt costs a+1 directed bits. -/

namespace RandomKripke
variable {n m a b : Nat}

theorem shadow_trials {p : FairWord n → Prop} {d : Nat} (l : VertexSet n)
    (nd : l.Nodup) (L : Fin n → EdgeList n) (q : Fin n → Fin n → Fin n → Prop)
    (size : ∀ y ∈ l, (L y).length = d)
    (simple : ∀ y ∈ l, (L y).Nodup)
    (keep : ∀ y ∈ l, ∀ e ∈ L y, ∀ w, p (flipEdge e.1 e.2 w) ↔ p w)
    (apart : ∀ y ∈ l, ∀ z ∈ l, y ≠ z → ∀ e ∈ L y, e ∉ L z) :
    (2^d)^l.length * eventCount (fun w => p w ∧ ∀ y ∈ l, ¬ matchesBits (L y) (q y) w) =
      (2^d-1)^l.length * eventCount p := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy,nd⟩ := List.nodup_cons.mp nd
    have sub := fun z (h : z ∈ l) => List.mem_cons_of_mem y h
    have mem : y ∈ y::l := List.mem_cons_self
    have step := ih nd (fun z h => size z (sub z h)) (fun z h => simple z (sub z h))
      (fun z h => keep z (sub z h)) (fun z h u hu => apart z (sub z h) u (sub u hu))
    let r := fun w => p w ∧ ∀ z ∈ l, ¬ matchesBits (L z) (q z) w
    have stable : ∀ e ∈ L y, ∀ w, r (flipEdge e.1 e.2 w) ↔ r w := by
      rintro ⟨u,v⟩ e w
      refine and_congr (keep y mem _ e w) (forall_congr' fun z => ?_)
      apply forall_congr'
      intro hz
      exact not_congr (matches_stable _ (apart y mem z (sub z hz) (by grind) _ e) w)
    have cnt := matches_count _ (q y) r (simple _ mem) stable
    rw [size _ mem] at cnt
    have split := event_split r (matchesBits (L y) (q y))
    have left : 2^d * eventCount (fun w => p w ∧ ∀ z ∈ y::l, ¬ matchesBits (L z) (q z) w) =
        (2^d-1)*eventCount r := by
      rw [event_congr (q := fun w => r w ∧ ¬ matchesBits (L y) (q y) w)
        (by intro w; simp [r]; grind)]
      have h := congrArg (fun t => 2^d*t) split
      rw [Nat.mul_add,cnt] at h
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,left,Nat.mul_left_comm,step,Nat.pow_succ']
    ac_rfl

variable (P : PoolLayout n m a b) (s : Selection m a b) (E : Omissions m)

def shadowFree (x : Fin n) := fibreLabel P s x = none ∧ x ∉ hitList P s none

theorem shadow_trials_list (x : Fin n) :
    ∃ l : VertexSet n, l.Nodup ∧ n ≤ l.length + (m*a+a+1) ∧
      ∀ y ∈ l, shadowFree P s y ∧ x ≠ y := by
  let bad := x :: ((slots m a).map (chosen P s) ++ hitList P s none)
  have len : bad.length = m*a+a+1 := by simp [bad,slots_length,hit_length]
  let U := fun y => y ∈ bad
  have le := points_cover (P := U) (l := bad) (fun _ h => h)
  obtain ⟨l,nd,sz,mem⟩ := complement_list _ (points_nodup U)
  refine ⟨l,nd,by omega,?_⟩
  intro y h
  have out : y ∉ bad := fun hy => (mem y).mp h (points_mem.mpr hy)
  simp only [bad,List.mem_cons,List.mem_append,List.mem_map,slot_mem,true_and] at out
  refine ⟨⟨?_,by grind⟩,by grind⟩
  cases eq : fibreLabel P s y with
  | none => rfl
  | some i =>
    obtain ⟨j,hj⟩ := label_some P s eq
    exact False.elim (out (Or.inr (Or.inl ⟨(i,j),hj⟩)))

theorem shadow_free_disjoint {y : Fin n} (free : shadowFree P s y) (q : ShadowTag m) :
    y ∉ hitList P s (shadowDest q) := by
  cases h : shadowDest q with
  | none => exact free.2
  | some i => exact fun mem => by have := hit_label P s _ y mem; rw [free.1] at this; contradiction

def shadowAttempt (x : Fin n) (q : ShadowTag m) (y : Fin n) :=
  (x,y) :: shadowLine P s q y

theorem shadow_attempt_simple (x : Fin n) (q : ShadowTag m) (ok : shadowTarget P s q x)
    (y : Fin n) (ne : x ≠ y) : (shadowAttempt P s x q y).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,shadow_line_nodup _ _ _ _⟩
  rw [shadow_line_mem]
  rcases q with _|⟨_|_,i⟩
  · simp [shadowIn,ne]
  · simp [shadowIn,ne]
  simpa [shadowIn,shadowDest,← shadow_fibre_iff] using
    (show fibreLabel P s x ≠ some i from fun h => ok i h rfl)

theorem shadow_attempt_apart (x : Fin n) (q : ShadowTag m)
    {y z : Fin n} (fy : shadowFree P s y) (fz : shadowFree P s z)
    (xy : x ≠ y) (xz : x ≠ z) (ne : y ≠ z)
    (e : Fin n × Fin n) (he : e ∈ shadowAttempt P s x q y) :
    e ∉ shadowAttempt P s x q z := by
  rcases e with ⟨i,j⟩
  have := shadow_free_disjoint P s fy q
  have := shadow_free_disjoint P s fz q
  simp only [shadowAttempt,List.mem_cons,Prod.mk.injEq,shadow_line_mem] at he ⊢
  split at he <;> grind

theorem shadow_line_fresh {y : Fin n} (hy : fibreLabel P s y = none) (q : ShadowTag m)
    (e : Fin n × Fin n) (mem : e ∈ shadowLine P s q y) : e ∉ shadowEdges P E s := by
  rcases e with ⟨i,j⟩
  rw [shadow_line_mem] at mem
  rw [shadow_edges_iff]
  split at mem <;> grind

theorem shadow_hole_bound (room : 2^(a+1)*(2*a) + (m*a+a+1) ≤ n)
    (x : Fin n) (q : ShadowTag m) (ok : shadowTarget P s q x) :
    2^(2*a) * eventCount (fun w => shadowStart P E s w ∧
      ¬ ∃ y, fibreLabel P s y = none ∧ fairRows n w x y ∧ absent (shadowLine P s q y) w) ≤
        eventCount (shadowStart P E s) := by
  obtain ⟨l,nd,le,free⟩ := shadow_trials_list P s x
  let L := shadowAttempt P s x q
  let yes := fun (y u v : Fin n) => (u,v) = (x,y)
  have len (y) (_ : y ∈ l) : (L y).length = a+1 := by
    simp [L,shadowAttempt,shadow_line_length]
  have simple (y) (h : y ∈ l) := shadow_attempt_simple P s x q ok y (free _ h).2
  have keep (y) (h : y ∈ l) (e) (mem : e ∈ L y) (w : FairWord n) :
      shadowStart P E s (flipEdge e.1 e.2 w) ↔ shadowStart P E s w := by
    apply absent_stable
    have out := (free _ h).1.1
    rcases List.mem_cons.mp mem with rfl|e'
    · simp [shadow_edges_iff,out]
    exact shadow_line_fresh P s E out q _ e'
  have eq := shadow_trials l nd L yes len simple keep
    (fun y h z hz => shadow_attempt_apart P s x q (free _ h).1 (free _ hz).1
      (free _ h).2 (free _ hz).2)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := l.length) (Nat.two_pow_pos (a+1)))
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (event_mono (q := fun w => shadowStart P E s w ∧ ∀ y ∈ l, ¬ matchesBits (L y) (yes y) w) ?_))) ?_
  rotate_left
  · rw [eq,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (fair_blocks _ _ _ (Nat.two_pow_pos _) (by omega))
  rintro w ⟨start,no⟩
  refine ⟨start,fun y hy hit => no ⟨y,(free _ hy).1.1,?_,?_⟩⟩
  · exact (hit (x,y) List.mem_cons_self).mpr rfl
  rintro ⟨i,j⟩ h e
  have same := (hit (i,j) (List.mem_cons_of_mem _ h)).mp e
  exact (List.nodup_cons.mp (simple y hy)).1 ((show (i,j) = (x,y) from same) ▸ h)

end RandomKripke
