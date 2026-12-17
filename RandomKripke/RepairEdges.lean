import RandomKripke.RepairSelections

/-! Exact counts for one or two families of absent directed edges.
A shared edge contributes one factor of two to the second moment. -/

namespace RandomKripke

abbrev EdgeList (n : Nat) := List (Fin n × Fin n)
variable {n m a b : Nat}

def absent (l : EdgeList n) (w : FairWord n) :=
  ∀ e ∈ l, ¬ fairRows n w e.1 e.2

theorem absent_stable (l : EdgeList n) (x y : Fin n) (h : (x,y) ∉ l) (w : FairWord n) :
    absent l (flipEdge x y w) ↔ absent l w := by
  unfold absent
  apply forall_congr'
  rintro ⟨i,j⟩
  by_cases he : (i,j) ∈ l
  · have ne : x ≠ i ∨ y ≠ j := by grind
    rw [flip_edge_other w ne]
  · simp [he]

theorem absent_pair_count (l s : EdgeList n) (hs : s.Nodup) :
    2^s.length * eventCount (fun w => absent l w ∧ absent s w) =
      2^(tally s (fun e => mark (e ∈ l))) * eventCount (absent l) := by
  induction s with
  | nil =>
    have he : (fun w => absent l w ∧ absent [] w) = absent l := by
      funext w
      simp [absent]
    rw [he]
    rfl
  | cons e s ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hs
    have hi := ih hd
    rw [List.length_cons,Nat.pow_succ,tally_cons]
    by_cases he : e ∈ l
    · have eq : (fun w => absent l w ∧ absent (e::s) w) =
          (fun w => absent l w ∧ absent s w) := by
        funext w
        simp only [absent,List.forall_mem_cons]
        grind
      rw [eq,show mark (e ∈ l) = 1 by simp [mark,he],Nat.pow_add,Nat.pow_one,
        Nat.mul_comm (2^s.length),Nat.mul_assoc,hi,Nat.mul_assoc]
    · let q := fun w => absent l w ∧ absent s w
      have fresh : ∀ w, (¬q (flipEdge e.1 e.2 w)) ↔ ¬q w := fun w =>
        not_congr (and_congr (absent_stable l _ _ he w) (absent_stable s _ _ hne w))
      have half : 2 * eventCount (fun w => absent l w ∧ absent (e::s) w) = eventCount q := by
        unfold eventCount
        rw [show (fun w => ¬ (absent l w ∧ absent (e::s) w)) =
            fun w => ¬ q w ∨ fairRows n w e.1 e.2 by
          funext w
          simp only [q,absent,List.forall_mem_cons]
          grind]
        exact fair_half _ _ _ (flip_edge_twice _ _) fresh (flip_edge_self e.1 e.2)
      rw [Nat.mul_assoc,half,show mark (e ∈ l) = 0 by simp [mark,he],Nat.zero_add]
      exact hi

theorem absent_count (l : EdgeList n) (hl : l.Nodup) :
    2^l.length * eventCount (absent l) = wordCount n := by
  have he : (fun w => absent [] w ∧ absent l w) = absent l := by
    funext w
    simp [absent]
  have hh := absent_pair_count [] l hl
  rw [he,event_all (p := absent []) (by simp [absent])] at hh
  simpa only [List.not_mem_nil,mark,↓reduceIte,tally_const,Nat.mul_zero,Nat.pow_zero,
    Nat.one_mul] using hh

/-- A layout puts each slot and each of its b choices at a distinct vertex,
and reserves a further a vertices for hits into the centre. -/
structure PoolLayout (n m a b : Nat) where
  point : Slot m a → Fin b → Fin n
  unique : ∀ i u j v, point i u = point j v → i = j ∧ u = v
  reserve : Fin a → Fin n
  distinct : ∀ i j, reserve i = reserve j → i = j
  outside : ∀ i j v, reserve i ≠ point j v

abbrev Selection (m a b : Nat) := Slot m a → Fin b

variable (P : PoolLayout n m a b) (h : Fin m)

def chosen (s : Selection m a b) (i : Slot m a) := P.point i (s i)

theorem chosen_inj (s : Selection m a b) (i j : Slot m a)
    (he : chosen P s i = chosen P s j) : i = j := (P.unique _ _ _ _ he).1

def drawnEdge (s : Selection m a b) (e : SlotPair m a) : Fin n × Fin n :=
  (chosen P s e.1, chosen P s e.2)

def drawnEdges (s : Selection m a b) := (forbiddenSlots h a).map (drawnEdge P s)

theorem drawn_nodup (s : Selection m a b) : (drawnEdges P h s).Nodup := by
  apply mapped_nodup _ (forbidden_nodup _ _)
  intro i j e
  exact Prod.ext (chosen_inj P s _ _ (congrArg Prod.fst e))
    (chosen_inj P s _ _ (congrArg Prod.snd e))

theorem shared_edge (s t : Selection m a b) (e : SlotPair m a) (he : e ∈ forbiddenSlots h a) :
    drawnEdge P t e ∈ drawnEdges P h s ↔ s e.1 = t e.1 ∧ s e.2 = t e.2 := by
  constructor
  · intro hx
    obtain ⟨f,_,hf⟩ := List.mem_map.mp hx
    have ha := P.unique _ _ _ _ (congrArg Prod.fst hf)
    have hb := P.unique _ _ _ _ (congrArg Prod.snd hf)
    have eq := Prod.ext ha.1 hb.1
    subst f
    exact ⟨ha.2,hb.2⟩
  · rintro ⟨h₁,h₂⟩
    exact List.mem_map.mpr ⟨e,he,by simp [drawnEdge,chosen,h₁,h₂]⟩

def partialPath (s : Selection m a b) := absent (drawnEdges P h s)

def pathDenom (h : Fin m) (a : Nat) := 2^(forbiddenSlots h a).length

theorem partial_count (s : Selection m a b) :
    pathDenom h a * eventCount (partialPath P h s) = wordCount n := by
  have he := absent_count _ (drawn_nodup P h s)
  rw [drawnEdges,List.length_map] at he
  exact he

theorem pair_path_bound (s t : Selection m a b) (H : Nat) (hH : (m-1)*a ≤ m*H) :
    (pathDenom h a)^2 * eventCount (fun w => partialPath P h s w ∧ partialPath P h t w) ≤
      wordCount n * 2^(H*agreements (slots m a) s t) := by
  have hp := absent_pair_count (drawnEdges P h s) _ (drawn_nodup P h t)
  have hl : (drawnEdges P h t).length = (forbiddenSlots h a).length := List.length_map _
  rw [hl] at hp
  let f := fun i => mark (s i = t i)
  have ht : tally (drawnEdges P h t) (fun e => mark (e ∈ drawnEdges P h s)) ≤
      H*agreements (slots m a) s t := by
    rw [drawnEdges,tally_map]
    apply Nat.le_trans _ (slot_overlap h f (by intro i; unfold f mark; split <;> decide) H hH)
    apply tally_mono
    intro e he
    rw [shared_edge P h s t e he,mark_and]
    exact Nat.le_refl _
  unfold partialPath pathDenom
  rw [Nat.pow_two,Nat.mul_assoc,hp,Nat.mul_left_comm,Nat.mul_comm _ (2^_ * eventCount _)]
  rw [show 2^(forbiddenSlots h a).length * eventCount (absent (drawnEdges P h s)) =
    wordCount n from partial_count P h s]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)

theorem repair_second (z : Fin b) (H : Nat) (hH : (m-1)*a ≤ m*H)
    (hb : 2*(m*a)*2^H ≤ b) (s : Selection m a b) :
    (pathDenom h a)^2 * tally (selections z (slots m a)) (fun t =>
      eventCount (fun w => partialPath P h s w ∧ partialPath P h t w)) ≤
        2*(selections z (slots m a)).length*wordCount n := by
  rw [← tally_mul]
  apply Nat.le_trans (tally_mono _ (fun t _ => pair_path_bound P h s t H hH))
  rw [tally_mul,Nat.mul_comm _ (wordCount n)]
  apply Nat.mul_le_mul_left
  exact agreement_factor z s H _ (slots_nodup _ _) (by rwa [slots_length])

end RandomKripke
