import RandomKripke.RepairEdges

/-! Complete a partial selection to a bounded morphism. Every positive
requirement is tested on a list of a vertices with unused edge bits. -/

namespace RandomKripke

variable {n m a b : Nat} (P : PoolLayout n m a b) (h : Fin m) (s : Selection m a b)

open Classical in
noncomputable def fibreLabel (x : Fin n) : Option (Fin m) :=
  if e : ∃ i, chosen P s i = x then some (Classical.choose e).1 else none

theorem label_chosen (i : Slot m a) : fibreLabel P s (chosen P s i) = some i.1 := by
  unfold fibreLabel
  split
  · rename_i he
    rw [chosen_inj P s _ _ (Classical.choose_spec he)]
  · rename_i he
    exact False.elim (he ⟨i,rfl⟩)

theorem label_reserve (i : Fin a) : fibreLabel P s (P.reserve i) = none := by
  have he : ¬ ∃ j, chosen P s j = P.reserve i := by
    rintro ⟨j,hj⟩
    exact P.outside i j (s j) hj.symm
  simp [fibreLabel,he]

theorem label_some {x : Fin n} {i : Fin m} (hx : fibreLabel P s x = some i) :
    ∃ j : Fin a, chosen P s (i,j) = x := by
  unfold fibreLabel at hx
  split at hx
  · rename_i he
    have eq := Option.some.inj hx
    subst i
    exact ⟨_,Classical.choose_spec he⟩
  · contradiction

def repaired (h : Fin m) := fill (cycle m) (some h)

theorem repaired_some (i j : Fin m) :
    ¬ repaired h (some i) (some j) ↔ j = nextIndex i ∧ j ≠ h := by
  change ¬ (some j ≠ some (nextIndex i) ∨ some j = some h) ↔ _
  simp

theorem drawn_iff (x y : Fin n) :
    (x,y) ∈ drawnEdges P h s ↔ ¬ repaired h (fibreLabel P s x) (fibreLabel P s y) := by
  constructor
  · intro he
    obtain ⟨⟨i,j⟩,hm,eq⟩ := List.mem_map.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [label_chosen,label_chosen,repaired_some]
    exact (forbidden_mem h (i,j)).mp hm
  · cases hx : fibreLabel P s x with
    | none => simp [repaired,fill,cycle]
    | some i =>
      cases hy : fibreLabel P s y with
      | none => simp [repaired,fill,cycle]
      | some j =>
        rw [repaired_some]
        intro bad
        obtain ⟨u,rfl⟩ := label_some P s hx
        obtain ⟨v,rfl⟩ := label_some P s hy
        exact List.mem_map.mpr ⟨((i,u),(j,v)),(forbidden_mem _ _).mpr bad,rfl⟩

def hitList : Option (Fin m) → VertexSet n
  | none => (List.finRange a).map P.reserve
  | some i => (List.finRange a).map (fun j => chosen P s (i,j))

theorem hit_length (i : Option (Fin m)) : (hitList P s i).length = a := by
  cases i <;> simp [hitList]

theorem hit_nodup (i : Option (Fin m)) : (hitList P s i).Nodup := by
  cases i with
  | none => exact mapped_nodup _ (List.nodup_finRange _) _ P.distinct
  | some i =>
    apply mapped_nodup _ (List.nodup_finRange _)
    intro u v e
    exact congrArg Prod.snd (chosen_inj P s _ _ e)

theorem hit_label (i : Option (Fin m)) (x : Fin n) (hx : x ∈ hitList P s i) :
    fibreLabel P s x = i := by
  cases i with
  | none =>
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    exact label_reserve P s u
  | some i =>
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    exact label_chosen P s (i,u)

def allLabels (m : Nat) : List (Option (Fin m)) := none :: (List.finRange m).map some

theorem labels_cover (i : Option (Fin m)) : i ∈ allLabels m := by
  cases i <;> simp [allLabels,List.mem_finRange]

def missingHit (x : Fin n) (i : Option (Fin m)) (w : FairWord n) :=
  repaired h (fibreLabel P s x) i ∧ missesRow x (hitList P s i) w

def incompletePath (w : FairWord n) :=
  ∃ x ∈ List.finRange n, ∃ i ∈ allLabels m, missingHit P h s x i w

def completePath (w : FairWord n) := partialPath P h s w ∧ ¬ incompletePath P h s w

theorem completed_image (ha : 0 < a) (w : FairWord n) (hc : completePath P h s w) :
    repairEvent m h w := by
  refine ⟨fibreLabel P s,?_,?_⟩
  · intro i
    cases i with
    | none => exact ⟨_,label_reserve P s ⟨0,ha⟩⟩
    | some i => exact ⟨_,label_chosen P s (i,⟨0,ha⟩)⟩
  · intro x i
    constructor
    · intro hr
      apply Classical.byContradiction
      intro he
      apply hc.2
      refine ⟨x,List.mem_finRange x,i,labels_cover i,hr,?_⟩
      exact fun y hy edge => he ⟨y,edge,hit_label P s i y hy⟩
    · rintro ⟨y,edge,rfl⟩
      apply Classical.byContradiction
      intro bad
      exact hc.1 (x,y) ((drawn_iff P h s x y).mpr bad) edge

theorem hit_failure (x : Fin n) (i : Option (Fin m)) :
    2^a * eventCount (fun w => partialPath P h s w ∧ missingHit P h s x i w) ≤
      eventCount (partialPath P h s) := by
  by_cases hr : repaired h (fibreLabel P s x) i
  · have fresh : untouched (partialPath P h s) x (hitList P s i) := by
      intro y hy w
      apply absent_stable
      intro e
      have bad := (drawn_iff P h s x y).mp e
      rw [hit_label P s i y hy] at bad
      exact bad hr
    have he := single_row_count _ _ _ (hit_nodup P s i) fresh
    rw [hit_length] at he
    apply Nat.le_trans _ (Nat.le_of_eq he)
    apply Nat.mul_le_mul_left
    exact event_mono (fun _ hw => ⟨hw.1,hw.2.2⟩)
  · rw [event_none (by simp [missingHit,hr]),Nat.mul_zero]
    exact Nat.zero_le _

theorem incomplete_count :
    2^a * eventCount (fun w => partialPath P h s w ∧ incompletePath P h s w) ≤
      n*(m+1)*eventCount (partialPath P h s) := by
  let B := fun x i w => partialPath P h s w ∧ missingHit P h s x i w
  let C := eventCount (partialPath P h s)
  have inner (x : Fin n) (_ : x ∈ List.finRange n) :
      2^a*eventCount (fun w => ∃ i ∈ allLabels m, B x i w) ≤ (C*(m+1))*1 := by
    have hx := event_many (allLabels m) (B x) (2^a) C (fun _ => 1)
      (fun i _ => by rw [Nat.mul_one]; exact hit_failure P h s x i)
    have eq : ((allLabels m).map (fun _ => 1)).sum = m+1 := by
      change tally _ _ = _
      simp [tally_const,allLabels]
    rwa [eq,← Nat.mul_one (C*(m+1))] at hx
  have hu := event_many (List.finRange n) (fun x w => ∃ i ∈ allLabels m, B x i w)
    (2^a) (C*(m+1)) (fun _ => 1) inner
  have eq : ((List.finRange n).map (fun _ => 1)).sum = n := by
    change tally _ _ = _
    simp [tally_const]
  rw [eq] at hu
  apply Nat.le_trans _ (Nat.le_trans hu (Nat.le_of_eq (by unfold C; ac_rfl)))
  apply Nat.mul_le_mul_left
  apply event_mono
  rintro w ⟨p,x,hx,i,hi,bad⟩
  exact ⟨x,hx,i,hi,p,bad⟩

theorem repair_first (room : 4*(n*(m+1)) ≤ 2^a) :
    3*wordCount n ≤ 4*pathDenom h a * eventCount (completePath P h s) := by
  let weak := partialPath P h s
  let bad := fun w => weak w ∧ incompletePath P h s w
  have h4 : 4*eventCount bad ≤ eventCount weak := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left 4 (incomplete_count P h s))
    rw [← Nat.mul_assoc 4]
    exact Nat.mul_le_mul_right _ room
  have split : eventCount bad + eventCount (completePath P h s) = eventCount weak :=
    event_split weak (incompletePath P h s)
  have hd : 3*eventCount weak ≤ 4*eventCount (completePath P h s) := by omega
  rw [← partial_count P h s,Nat.mul_left_comm 3,Nat.mul_comm 4 (pathDenom h a),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

include P in
theorem repair_density (ha : 0 < a) (z : Fin b)
    (H : Nat) (hH : (m-1)*a ≤ m*H) (hb : 2*(m*a)*2^H ≤ b)
    (room : 4*(n*(m+1)) ≤ 2^a) : wordCount n ≤ 4*eventCount (n := n) (repairEvent m h) := by
  have hl : 0 < (selections z (slots m a)).length := by
    rw [selections_length]
    exact Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt)
  exact quarter_from_moments _ hl (pathDenom h a) (partialPath P h)
    (completePath P h) _ (fun _ _ _ hc => hc.1)
    (fun t _ => completed_image P h t ha)
    (fun t _ => repair_first P h t room)
    (fun t _ => repair_second P h z H hH hb t)

end RandomKripke
