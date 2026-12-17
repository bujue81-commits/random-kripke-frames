import RandomKripke.RepairMoments

/-! The missing pairs form a directed path of complete rectangular blocks.
A rank along that path splits the charge of each pair between its ends. -/

namespace RandomKripke

section Grids
variable {α β γ : Type}

theorem mapped_nodup (l : List α) (hl : l.Nodup) (f : α → β)
    (inj : ∀ i j, f i = f j → i = j) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h (inj _ _ e)) hl

theorem blocks_nodup (l : List α) (hl : l.Nodup) (f : α → List β)
    (nd : ∀ i, (f i).Nodup) (dis : ∀ i x, x ∈ f i → ∀ j, x ∈ f j → i = j) :
    (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => nd i, List.Pairwise.imp ?_ hl⟩
  intro i j ne x hx y hy e
  subst y
  exact ne (dis i x hx j hy)

def grid (l : List α) (s : List β) := l.flatMap fun x => s.map (Prod.mk x)

theorem grid_length (l : List α) (s : List β) : (grid l s).length = l.length*s.length := by
  simp only [grid,List.length_flatMap,List.length_map]
  exact tally_const l s.length

theorem grid_mem (l : List α) (s : List β) (x : α × β) :
    x ∈ grid l s ↔ x.1 ∈ l ∧ x.2 ∈ s := by
  rcases x with ⟨i,j⟩
  simp [grid]

theorem grid_nodup {l : List α} {s : List β} (hl : l.Nodup) (hs : s.Nodup) :
    (grid l s).Nodup := by
  apply blocks_nodup _ hl _ (fun i => mapped_nodup _ hs _ (by simp))
  intro i x hx j hy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,e⟩ := List.mem_map.mp hy
  exact (congrArg Prod.fst e).symm

theorem tally_flat (l : List α) (f : α → List β) (g : β → Nat) :
    tally (l.flatMap f) g = tally l (fun i => tally (f i) g) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [tally,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *; rw [ih]

theorem tally_map (l : List α) (f : α → β) (g : β → Nat) :
    tally (l.map f) g = tally l (fun i => g (f i)) := by
  simp [tally, Function.comp_def]

theorem grid_tally (l : List α) (s : List β) (f : α → Nat) (g : β → Nat) :
    tally (grid l s) (fun x => f x.1 * g x.2) = tally l f * tally s g := by
  rw [grid,tally_flat,Nat.mul_comm,← tally_mul]
  simp only [tally_map,tally_mul]
  rw [← tally_mul]
  apply congrArg List.sum
  exact List.map_congr_left (fun i _ => Nat.mul_comm _ _)

theorem tally_perm {l r : List α} (h : l.Perm r) (f : α → Nat) :
    tally l f = tally r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [tally_cons,ih]
  | swap _ _ _ => simp only [tally_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end Grids

variable {m a : Nat}

theorem next_tally (hm : 0 < m) (f : Fin m → Nat) :
    tally (List.finRange m) (fun i => f (nextIndex i)) = tally (List.finRange m) f := by
  have nd := mapped_nodup _ (List.nodup_finRange m) nextIndex
    (fun i j => (cycle_next_inj i j).mp)
  have perm : ((List.finRange m).map nextIndex).Perm (List.finRange m) := by
    rw [List.perm_ext_iff_of_nodup nd (List.nodup_finRange m)]
    intro i
    obtain ⟨j,hj⟩ := cycle_next_onto hm (nextIndex (m := m)) (fun _ => rfl) i
    exact ⟨fun _ => List.mem_finRange _,fun _ =>
      List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩⟩
  rw [← tally_map (List.finRange m) nextIndex f]
  exact tally_perm perm _

def pathRank (h i : Fin m) :=
  if h.val ≤ i.val then i.val-h.val else m+i.val-h.val

theorem path_rank_lt (h i : Fin m) : pathRank h i < m := by
  unfold pathRank
  split <;> omega

theorem path_rank_step (h i : Fin m) (ne : nextIndex i ≠ h) :
    pathRank h (nextIndex i) = pathRank h i + 1 := by
  have nv : (nextIndex i).val ≠ h.val := fun e => ne (Fin.ext e)
  have hs := cycle_next_val i
  unfold pathRank
  split at hs <;> split <;> split <;> omega

def pathTerm (h : Fin m) (k : Fin m → Nat) (i : Fin m) :=
  if nextIndex i = h then 0 else k i*k (nextIndex i)

theorem path_overlap (h : Fin m) (k : Fin m → Nat) (hk : ∀ i, k i ≤ a) :
    m*tally (List.finRange m) (pathTerm h k) ≤
      (m-1)*a*tally (List.finRange m) k := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt
  let f := fun i => (m-1-pathRank h i)*a*k i
  let g := fun i => pathRank h i*a*k i
  have charge (i : Fin m) : m*pathTerm h k i ≤ f i + g (nextIndex i) := by
    by_cases ne : nextIndex i = h
    · simp [pathTerm,ne]
    · have rank := path_rank_step h i ne
      have ht := path_rank_lt h i
      have eq : m-1-pathRank h i + pathRank h (nextIndex i) = m := by omega
      simp only [pathTerm,ne,↓reduceIte]
      rw [← congrArg (fun c => c * (k i*k (nextIndex i))) eq,Nat.add_mul]
      apply Nat.add_le_add
      · unfold f
        rw [Nat.mul_comm (k i),← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hk _))
      · unfold g
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hk _))
  rw [← tally_mul]
  apply Nat.le_trans (tally_mono _ (fun i _ => charge i))
  rw [tally_add,next_tally hm g,← tally_add,← tally_mul]
  apply tally_mono
  intro i _
  unfold f g
  rw [← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel (by have := path_rank_lt h i; omega)]
  exact Nat.le_refl _

abbrev Slot (m a : Nat) := Fin m × Fin a
abbrev SlotPair (m a : Nat) := Slot m a × Slot m a

def slots (m a : Nat) := grid (List.finRange m) (List.finRange a)

theorem slot_mem (x : Slot m a) : x ∈ slots m a :=
  (grid_mem _ _ _).mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem slots_length (m a : Nat) : (slots m a).length = m*a := by
  simp [slots,grid_length]

theorem slots_nodup (m a : Nat) : (slots m a).Nodup :=
  grid_nodup (List.nodup_finRange _) (List.nodup_finRange _)

def forbiddenBlock (a : Nat) (h i : Fin m) : List (SlotPair m a) :=
  if nextIndex i = h then [] else
    (slots a a).map (fun e => ((i,e.1),(nextIndex i,e.2)))

def forbiddenSlots (h : Fin m) (a : Nat) :=
  (List.finRange m).flatMap (forbiddenBlock a h)

theorem block_mem (a : Nat) (h i : Fin m) (e : SlotPair m a) :
    e ∈ forbiddenBlock a h i ↔ e.1.1 = i ∧ e.2.1 = nextIndex i ∧ nextIndex i ≠ h := by
  rcases e with ⟨⟨j,u⟩,⟨k,v⟩⟩
  simp only [forbiddenBlock]
  split
  · simp_all
  · constructor
    · intro he
      obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp he
      simp at eq
      grind
    · rintro ⟨rfl,rfl,_⟩
      exact List.mem_map.mpr ⟨(u,v),slot_mem _,rfl⟩

theorem forbidden_mem (h : Fin m) (e : SlotPair m a) :
    e ∈ forbiddenSlots h a ↔ e.2.1 = nextIndex e.1.1 ∧ e.2.1 ≠ h := by
  rw [forbiddenSlots,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨rfl,h₁,h₂⟩ := (block_mem _ _ _ _).mp hi
    exact ⟨h₁,h₁ ▸ h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,List.mem_finRange _,(block_mem _ _ _ _).mpr ⟨rfl,h₁,h₁ ▸ h₂⟩⟩

theorem forbidden_nodup (h : Fin m) (a : Nat) : (forbiddenSlots h a).Nodup := by
  apply blocks_nodup _ (List.nodup_finRange _)
  · intro i
    unfold forbiddenBlock
    split
    · simp
    · apply mapped_nodup _ (slots_nodup _ _)
      intro x y e
      exact Prod.ext (congrArg (fun z => z.1.2) e) (congrArg (fun z => z.2.2) e)
  · intro i e h₁ j h₂
    exact ((block_mem _ _ _ _).mp h₁).1.symm.trans ((block_mem _ _ _ _).mp h₂).1

/-- Count common slots at each vertex. The overlap score only uses slots
on which two choices picked the same point. -/
theorem slot_overlap (h : Fin m) (f : Slot m a → Nat) (hf : ∀ x, f x ≤ 1)
    (H : Nat) (hH : (m-1)*a ≤ m*H) :
    tally (forbiddenSlots h a) (fun e => f e.1*f e.2) ≤ H*tally (slots m a) f := by
  let k := fun i => tally (List.finRange a) (fun j => f (i,j))
  have hk (i : Fin m) : k i ≤ a := by
    have hle := tally_mono (List.finRange a) (fun j _ => hf (i,j))
    rwa [tally_const,List.length_finRange,Nat.mul_one] at hle
  have eq (i : Fin m) : tally (forbiddenBlock a h i) (fun e => f e.1*f e.2) =
      pathTerm h k i := by
    unfold forbiddenBlock pathTerm
    split
    · rfl
    · rw [tally_map]
      exact grid_tally _ _ (fun j => f (i,j)) (fun j => f (nextIndex i,j))
  have ht : tally (slots m a) f = tally (List.finRange m) k := by
    simp only [slots,grid,tally_flat,tally_map,k]
  rw [ht,forbiddenSlots,tally_flat]
  simp only [eq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt)
  apply Nat.le_trans (path_overlap h k hk)
  rw [← Nat.mul_assoc m]
  exact Nat.mul_le_mul_right _ hH

end RandomKripke
