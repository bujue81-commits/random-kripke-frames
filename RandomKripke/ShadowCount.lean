import RandomKripke.ShadowTrials

/-! Relative loss when completing a fixed placement, prior to choosing a witness. -/
namespace RandomKripke
variable {n m a b : Nat}

theorem shadow_union {X : Type} (l : List X) (cover : ∀ x, x ∈ l)
    (p : FairWord n → Prop) (f : X → FairWord n → Prop)
    (D : Nat) (h : ∀ x, D*eventCount (fun w => p w ∧ f x w) ≤ eventCount p)
    {bad : FairWord n → Prop} (sub : ∀ w, bad w → ∃ x, f x w) :
    D*eventCount (fun w => p w ∧ bad w) ≤ l.length*eventCount p := by
  have u := event_many l (fun x w => p w ∧ f x w) D (eventCount p)
    (fun _ => 1) (fun i _ => by rw [Nat.mul_one]; exact h i)
  rw [show (l.map (fun _ => 1)).sum = l.length by
    change tally l _ = _
    rw [tally_const,Nat.mul_one],Nat.mul_comm (eventCount p)] at u
  apply Nat.le_trans _ u
  apply Nat.mul_le_mul_left
  apply event_mono
  rintro w ⟨hp,hb⟩
  obtain ⟨x,hx⟩ := sub w hb
  exact ⟨x,cover x,hp,hx⟩

variable (P : PoolLayout n m a b) (s : Selection m a b) (E : Omissions m)

theorem shadow_internal_count :
    2^a * eventCount (fun w => shadowStart P E s w ∧ shadowInternal P s E w) ≤
      (m*a*m)*eventCount (shadowStart P E s) := by
  let l := grid (slots m a) (List.finRange m)
  let f := fun (t : Slot m a × Fin m) w => (t.1.1,t.2) ∉ E ∧
    missesRow (chosen P s t.1) (hitList P s (some t.2)) w
  rw [show m*a*m = l.length by simp [l,grid_length,slots_length]]
  apply shadow_union l (fun _ => (grid_mem _ _ _).mpr ⟨slot_mem _,List.mem_finRange _⟩)
    _ f _ _ (fun _ ⟨i,j,h⟩ => ⟨(i,j),h⟩)
  rintro ⟨i,j⟩
  by_cases e : (i.1,j) ∈ E
  · simp [f,e,event_none]
  have fresh : untouched (shadowStart P E s) (chosen P s i) (hitList P s (some j)) := by
    intro y hy w
    apply absent_stable
    simp [shadow_edges_iff,label_chosen,hit_label P s (some j) y hy,e]
  have count := single_row_count _ _ _ (hit_nodup P s (some j)) fresh
  rw [hit_length] at count
  exact Nat.le_trans (Nat.mul_le_mul_left _ (event_mono (fun _ h => ⟨h.1,h.2.2⟩))) (Nat.le_of_eq count)

theorem shadow_lines_disjoint {y : Fin n} (out : fibreLabel P s y = none)
    {q r : ShadowTag m} (ne : q ≠ r) (e : Fin n × Fin n) (hq : e ∈ shadowLine P s q y)
    (hr : e ∈ shadowLine P s r y) : False := by
  rcases e with ⟨i,j⟩
  have mem (t) (h : (i,j) ∈ shadowLine P s t y) :
      if shadowIn t then j = y ∧ fibreLabel P s i = shadowDest t
      else i = y ∧ fibreLabel P s j = shadowDest t := by
    rw [shadow_line_mem] at h
    split <;> rename_i he <;> simp only [he,↓reduceIte] at h <;>
      exact ⟨h.1,hit_label _ _ _ _ h.2⟩
  have a₁ := mem q hq
  have a₂ := mem r hr
  rcases q with _|⟨_|_,u⟩ <;> rcases r with _|⟨_|_,v⟩ <;>
    simp [shadowIn,shadowDest] at a₁ a₂ ne <;> grind

theorem shadow_double_bound (y : Fin n) (out : fibreLabel P s y = none)
    (q r : ShadowTag m) (ne : q ≠ r) :
    2^(2*a) * eventCount (fun w => shadowStart P E s w ∧
      absent (shadowLine P s q y) w ∧ absent (shadowLine P s r y) w) ≤
        eventCount (shadowStart P E s) := by
  let l := shadowLine P s q y ++ shadowLine P s r y
  have nd : l.Nodup := by
    refine List.nodup_append.mpr ⟨shadow_line_nodup _ _ _ _,shadow_line_nodup _ _ _ _,?_⟩
    rintro u hu v hv rfl
    exact shadow_lines_disjoint P s out ne _ hu hv
  have cnt := matches_count l (fun _ _ => False) (shadowStart P E s) nd
    (by
      intro e he w
      apply absent_stable
      rcases List.mem_append.mp he with h | h
      · exact shadow_line_fresh P s E out q e h
      exact shadow_line_fresh P s E out r e h)
  rw [show l.length = 2*a by simp [l,shadow_line_length,Nat.two_mul]] at cnt
  apply Nat.le_trans _ (Nat.le_of_eq cnt)
  apply Nat.mul_le_mul_left
  apply event_mono
  rintro w ⟨start,u,v⟩
  refine ⟨start,fun e he => iff_false_intro ?_⟩
  exact (List.mem_append.mp he).elim (u e) (v e)

theorem shadow_double_count :
    2^(2*a) * eventCount (fun w => shadowStart P E s w ∧ shadowDouble P s w) ≤
      (n*((2*m+1)*(2*m+1)))*eventCount (shadowStart P E s) := by
  let l := grid (List.finRange n) (grid (shadowTags m) (shadowTags m))
  let f := fun (t : Fin n × ShadowTag m × ShadowTag m) w =>
    fibreLabel P s t.1 = none ∧ t.2.1 ≠ t.2.2 ∧
      absent (shadowLine P s t.2.1 t.1) w ∧ absent (shadowLine P s t.2.2 t.1) w
  rw [show n*((2*m+1)*(2*m+1)) = l.length by simp [l,grid_length,shadow_tags_length]]
  apply shadow_union l (fun _ => (grid_mem _ _ _).mpr ⟨List.mem_finRange _,
    (grid_mem _ _ _).mpr ⟨shadow_tags_cover _,shadow_tags_cover _⟩⟩)
    _ f _ _ (fun _ ⟨x,h,q,r,ne,u,v⟩ => ⟨(x,q,r),h,ne,u,v⟩)
  rintro ⟨x,q,r⟩
  by_cases ok : fibreLabel P s x = none ∧ q ≠ r
  · apply Nat.le_trans _ (shadow_double_bound P s E x ok.1 q r ok.2)
    exact Nat.mul_le_mul_left _ (event_mono (fun _ h => ⟨h.1,h.2.2.2⟩))
  rw [event_none (fun _ h => ok ⟨h.2.1,h.2.2.1⟩),Nat.mul_zero]
  exact Nat.zero_le _

theorem shadow_hole_count (room : 2^(a+1)*(2*a) + (m*a+a+1) ≤ n) :
    2^(2*a) * eventCount (fun w => shadowStart P E s w ∧ shadowHole P s w) ≤
      (n*(2*m+1))*eventCount (shadowStart P E s) := by
  let l := grid (List.finRange n) (shadowTags m)
  let f := fun (t : Fin n × ShadowTag m) w => shadowTarget P s t.2 t.1 ∧
    ¬ ∃ y, fibreLabel P s y = none ∧ fairRows n w t.1 y ∧ absent (shadowLine P s t.2 y) w
  rw [show n*(2*m+1) = l.length by simp [l,grid_length,shadow_tags_length]]
  apply shadow_union l (fun _ => (grid_mem _ _ _).mpr ⟨List.mem_finRange _,shadow_tags_cover _⟩)
    _ f _ _ (fun _ ⟨x,q,h⟩ => ⟨(x,q),h⟩)
  rintro ⟨x,q⟩
  by_cases ok : shadowTarget P s q x
  · apply Nat.le_trans _ (shadow_hole_bound P s E room x q ok)
    exact Nat.mul_le_mul_left _ (event_mono (fun _ h => ⟨h.1,h.2.2⟩))
  rw [event_none (fun _ h => ok h.2.1),Nat.mul_zero]
  exact Nat.zero_le _

end RandomKripke
