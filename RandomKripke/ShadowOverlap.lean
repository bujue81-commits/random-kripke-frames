import RandomKripke.FairSeparation

/-! Many logarithmic groups with a prescribed list of missing rectangles.
An induced density bound on the list controls every overlap of two choices. -/
namespace RandomKripke

variable {m a b n : Nat}
abbrev Omissions (m : Nat) := List (Fin m × Fin m)

def shadowSparse (E : Omissions m) :=
  E.Nodup ∧ ∀ f : Fin m → Nat, (∀ i, f i ≤ 1) →
    m * tally E (fun e => f e.1 * f e.2) ≤ (2*m-1) * tally (List.finRange m) f

theorem shadow_layers {E : Omissions m} (sp : shadowSparse E)
    (k : Fin m → Nat) (hk : ∀ i, k i ≤ a) :
    m * tally E (fun e => min (k e.1) (k e.2)) ≤ (2*m-1)*tally (List.finRange m) k := by
  induction a generalizing k with
  | zero =>
    have eq : k = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (hk i)
    simp [eq,tally_const]
  | succ a ih =>
    let f (i) : Nat := if k i = 0 then 0 else 1
    let g (i) := k i - 1
    have h := sp.2 f (fun i => by unfold f; split <;> decide)
    have t := ih g (fun i => by unfold g; have := hk i; omega)
    have one : (fun i => f i + g i) = k := by
      funext i
      unfold f g
      split <;> omega
    have two : (fun e : Fin m × Fin m => f e.1*f e.2 + min (g e.1) (g e.2)) =
        (fun e => min (k e.1) (k e.2)) := by
      funext e
      unfold f g
      split <;> split <;> omega
    have comb := Nat.add_le_add h t
    rwa [← Nat.mul_add,← Nat.mul_add,← tally_add,← tally_add,one,two] at comb

theorem shadow_products {E : Omissions m} (sp : shadowSparse E) (hm : 0 < m)
    (k : Fin m → Nat) (hk : ∀ i, k i ≤ a) (H : Nat) (hh : a*(2*m-1) ≤ m*H) :
    tally E (fun e => k e.1*k e.2) ≤ H*tally (List.finRange m) k := by
  have step (i j) : k i*k j ≤ a*min (k i) (k j) := by
    rw [Nat.min_def]
    split
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hk j)
    exact Nat.mul_le_mul_right _ (hk i)
  have le := tally_mono E (fun e _ => step e.1 e.2)
  rw [tally_mul] at le
  apply Nat.le_of_mul_le_mul_left _ hm
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (shadow_layers sp k hk))
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hh

def shadowBlock (a : Nat) (e : Fin m × Fin m) :=
  (slots a a).map (fun p => ((e.1,p.1),(e.2,p.2)))

def shadowSlots (E : Omissions m) (a : Nat) := E.flatMap (shadowBlock a)

theorem shadow_block_mem (e : Fin m × Fin m) (x : SlotPair m a) :
    x ∈ shadowBlock a e ↔ (x.1.1,x.2.1) = e := by
  rcases x with ⟨⟨i,u⟩,⟨j,v⟩⟩
  constructor
  · rintro h
    obtain ⟨⟨p,q⟩,_,eq⟩ := List.mem_map.mp h
    exact congrArg (fun z : SlotPair m a => (z.1.1,z.2.1)) eq.symm
  intro eq
  subst e
  exact List.mem_map.mpr ⟨(u,v),slot_mem _,rfl⟩

theorem shadow_slots_mem (E : Omissions m) (x : SlotPair m a) :
    x ∈ shadowSlots E a ↔ (x.1.1,x.2.1) ∈ E := by
  simp [shadowSlots,shadow_block_mem]

theorem shadow_slots_nodup {E : Omissions m} (nd : E.Nodup) :
    (shadowSlots E a).Nodup := by
  apply blocks_nodup E nd
  · intro e
    apply mapped_nodup _ (slots_nodup _ _)
    intro x y h
    exact congrArg (fun z : SlotPair m a => (z.1.2,z.2.2)) h
  intro i x hx j hj
  exact ((shadow_block_mem i x).mp hx).symm.trans ((shadow_block_mem j x).mp hj)

theorem shadow_overlap {E : Omissions m} (sp : shadowSparse E) (hm : 0 < m)
    (f : Slot m a → Nat) (hf : ∀ x, f x ≤ 1) (H : Nat) (hh : a*(2*m-1) ≤ m*H) :
    tally (shadowSlots E a) (fun e => f e.1 * f e.2) ≤ H*tally (slots m a) f := by
  let k := fun i => tally (List.finRange a) (fun j => f (i,j))
  have hk (i) : k i ≤ a := by
    have h := tally_mono (List.finRange a) (fun j _ => hf (i,j))
    rwa [tally_const,List.length_finRange,Nat.mul_one] at h
  have eq (e : Fin m × Fin m) :
      tally (shadowBlock a e) (fun p => f p.1 * f p.2) = k e.1 * k e.2 := by
    rw [shadowBlock,tally_map]
    exact grid_tally _ _ (fun j => f (e.1,j)) (fun j => f (e.2,j))
  have total : tally (slots m a) f = tally (List.finRange m) k := by
    simp only [slots,grid,tally_flat,tally_map,k]
  rw [total,shadowSlots,tally_flat]
  simp only [eq]
  exact shadow_products sp hm k hk H hh

variable (P : PoolLayout n m a b) (E : Omissions m)
def shadowEdges (s : Selection m a b) := (shadowSlots E a).map (drawnEdge P s)
def shadowStart (s : Selection m a b) := absent (shadowEdges P E s)
def shadowDenom (E : Omissions m) (a : Nat) := 2^(shadowSlots E a).length

theorem shadow_edges_nodup (sp : shadowSparse E) (s : Selection m a b) :
    (shadowEdges P E s).Nodup := by
  apply mapped_nodup _ (shadow_slots_nodup sp.1)
  intro i j e
  exact Prod.ext (chosen_inj P s _ _ (congrArg Prod.fst e))
    (chosen_inj P s _ _ (congrArg Prod.snd e))

theorem shadow_start_count (sp : shadowSparse E) (s : Selection m a b) :
    shadowDenom E a * eventCount (shadowStart P E s) = wordCount n := by
  have h := absent_count _ (shadow_edges_nodup P E sp s)
  rw [shadowEdges,List.length_map] at h
  exact h

theorem shadow_pair_bound (sp : shadowSparse E) (hm : 0 < m)
    (s t : Selection m a b) (H : Nat) (hh : a*(2*m-1) ≤ m*H) :
    (shadowDenom E a)^2 * eventCount (fun w => shadowStart P E s w ∧ shadowStart P E t w) ≤
      wordCount n * 2^(H*agreements (slots m a) s t) := by
  have hp := absent_pair_count (shadowEdges P E s) _ (shadow_edges_nodup P E sp t)
  have hl : (shadowEdges P E t).length = (shadowSlots E a).length := List.length_map _
  rw [hl] at hp
  let f := fun i => mark (s i = t i)
  have ht : tally (shadowEdges P E t) (fun e => mark (e ∈ shadowEdges P E s)) ≤
      H*agreements (slots m a) s t := by
    rw [shadowEdges,tally_map]
    apply Nat.le_trans _ (shadow_overlap sp hm f (by intro i; unfold f mark; split <;> decide) H hh)
    apply tally_mono
    intro e _
    have he : drawnEdge P t e ∈ shadowEdges P E s → s e.1 = t e.1 ∧ s e.2 = t e.2 := by
      intro h
      obtain ⟨j,_,eq⟩ := List.mem_map.mp h
      have ha := P.unique _ _ _ _ (congrArg Prod.fst eq)
      have hb := P.unique _ _ _ _ (congrArg Prod.snd eq)
      have eq' := Prod.ext ha.1 hb.1
      subst j
      exact ⟨ha.2,hb.2⟩
    unfold f
    rw [← mark_and]
    unfold mark
    split <;> split <;> grind
  unfold shadowStart shadowDenom
  rw [Nat.pow_two,Nat.mul_assoc,hp,Nat.mul_left_comm,Nat.mul_comm _ (2^_ * eventCount _)]
  rw [show 2^(shadowSlots E a).length * eventCount (absent (shadowEdges P E s)) =
    wordCount n from shadow_start_count P E sp s]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)

end RandomKripke
