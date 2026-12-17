import RandomKripke.GrowingTargets
import RandomKripke.ExplicitFrame

/-! Uniform validity for formulas of growing local modal cost. A centre
may depend on the valuation. The good event on the source does not. -/

namespace RandomKripke

section Marking

variable {X : Type} (R : X → X → Prop) (V : Nat → X → Prop)

def completeAt (c x y : X) := R x y ∨ x = c ∨ y = c

theorem pick_marker (P : X → Prop) :
    ∃ l : List X, l.length ≤ 1 ∧ ((∃ x, P x) → ∃ x ∈ l, P x) := by
  by_cases h : ∃ x, P x
  · obtain ⟨x,hx⟩ := h
    exact ⟨[x],Nat.le_refl _,fun _ => ⟨x,by simp,hx⟩⟩
  · exact ⟨[],Nat.zero_le _,fun e => False.elim (h e)⟩

/-- For a diamond mark one witness of the operand, if it exists, and
one point where the diamond fails, if there is one. The first protects
the new row and the second protects the new column. -/
theorem centre_markers (a : Formula) :
    ∃ l : List X, l.length ≤ 2 * cost a ∧
      ∀ c, (∀ y ∈ l, R y c ∧ R c y) →
      ∀ x, holds (completeAt R c) V a x ↔ holds R V a x := by
  induction a with
  | atom i => exact ⟨[],Nat.zero_le _,fun _ _ _ => Iff.rfl⟩
  | neg a ih =>
    obtain ⟨l,hl,h⟩ := ih
    exact ⟨l,hl,fun c hc x => not_congr (h c hc x)⟩
  | conj a b ia ib =>
    obtain ⟨l,hl,h⟩ := ia
    obtain ⟨s,hs,g⟩ := ib
    refine ⟨l ++ s,by rw [List.length_append,cost,Nat.mul_add]; omega,?_⟩
    intro c hc x
    rw [List.forall_mem_append] at hc
    exact and_congr (h c hc.1 x) (g c hc.2 x)
  | globalBox a ih =>
    obtain ⟨l,hl,h⟩ := ih
    exact ⟨l,hl,fun c hc _ => forall_congr' (h c hc)⟩
  | dia a ih =>
    obtain ⟨l,hl,h⟩ := ih
    obtain ⟨s,hs,hit⟩ := pick_marker (holds R V a)
    obtain ⟨t,ht,miss⟩ := pick_marker (fun x => ¬ holds R V (.dia a) x)
    refine ⟨l ++ (s ++ t),?_,?_⟩
    · rw [List.length_append,List.length_append,cost]
      omega
    intro c hc x
    rw [List.forall_mem_append,List.forall_mem_append] at hc
    constructor
    · rintro ⟨y,he,hy⟩
      have hya := (h c hc.1 y).mp hy
      rcases he with edge | rfl | rfl
      · exact ⟨y,edge,hya⟩
      · obtain ⟨z,hz,hza⟩ := hit ⟨y,hya⟩
        exact ⟨z,(hc.2.1 z hz).2,hza⟩
      · apply Classical.byContradiction
        intro hx
        obtain ⟨z,hz,hza⟩ := miss ⟨x,hx⟩
        exact hza ⟨y,(hc.2.2 z hz).1,hya⟩
    · rintro ⟨y,he,hy⟩
      exact ⟨y,Or.inl he,(h c hc.1 y).mpr hy⟩

end Marking

theorem common_for_markers {n k : Nat} {R : Fin n → Fin n → Prop}
    (hn : k ≤ n) (h : commonNeighbours R k) (l : List (Fin n)) (hl : l.length ≤ k) :
    ∃ c, ∀ x ∈ l, R x c ∧ R c x := by
  let s := (List.finRange n).filter (fun x => decide (x ∈ l))
  have nd : s.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have mem (x : Fin n) : x ∈ s ↔ x ∈ l := by simp [s,List.mem_finRange]
  have len := nd.length_le_of_subset (l₂ := l) (fun {x} => (mem x).mp)
  obtain ⟨c,hc⟩ := common_shrink hn (Nat.le_trans len hl) h s rfl nd
  exact ⟨c,fun x hx => hc x ((mem x).mpr hx)⟩

theorem common_transfers_base {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {n k : Nat} {R : Fin n → Fin n → Prop} (hn : k ≤ n) (h : commonNeighbours R k)
    (a : Formula) (ha : 2 * cost a ≤ k) (hv : valid B a) : valid R a := by
  intro V x
  obtain ⟨l,hl,mark⟩ := centre_markers R V a
  obtain ⟨c,hc⟩ := common_for_markers hn h l (Nat.le_trans hl ha)
  have cent : hasCentre (completeAt R c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨f,hf⟩ := (extension_image_iff ext _).mpr cent
  exact (mark c hc x).mp (image_valid hf hv V x)

/-- Fix only the cost bound. The source event is uniform over base frames,
formulas, numbers of letters, global modalities and valuations. -/
def transfersCost (d : Nat) : LabelledEvent :=
  fun _ R => ∀ B, realizesExtensions B → ∀ a, cost a ≤ d → valid B a → valid R a

theorem transfer_cost_count (n d : Nat) (hn : 2*d ≤ n) :
    (4^(2*d))^(n-2*d) * fairFailures (transfersCost d) n ≤
      n^(2*d) * ((4^(2*d)-1)^(n-2*d) * 2^(n*n)) := by
  apply Nat.le_trans _ (common_count n (2*d))
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  exact fun _ h _ ext a ha => common_transfers_base ext hn h a (by omega)

theorem fair_transfer_cost (d : Nat) : fairLimit (transfersCost d) := by
  intro t ht
  obtain ⟨N,hN⟩ := fair_common_neighbours (2*d) t ht
  refine ⟨max (2*d) N, ?_⟩
  intro n hn
  apply Nat.lt_of_le_of_lt _ (hN n (by omega))
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  exact fun _ h _ ext a ha =>
    common_transfers_base ext (by omega : 2*d ≤ n) h a (by omega)

theorem fair_base_validity {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {a : Formula} (hv : valid B a) : fairLimit (fun _ R => valid R a) :=
  fairTypical.mono (P := transfersCost (cost a)) (Q := fun _ R => valid R a)
    (fair_transfer_cost _) (fun _ _ h => h B ext a (Nat.le_refl _) hv)

def growingTransfer : LabelledEvent :=
  fun n R => ∀ d, fitsBudget n (2*d) → transfersCost d n R

theorem growing_transfer_of_common {n : Nat} {R : Fin n → Fin n → Prop}
    (h : growingCommon n R) : growingTransfer n R := by
  intro d hd B ext a ha
  have hn : 2*d ≤ n := by
    obtain ⟨_,_,hs⟩ := hd
    omega
  exact common_transfers_base ext hn (h _ hd) a (by omega)

theorem growing_transfer_rate (n : Nat) :
    n * fairFailures growingTransfer n ≤ 2^(n*n) := by
  apply Nat.le_trans _ (growing_common_rate n)
  exact Nat.mul_le_mul_left _ (bad_count_mono (fun _ h => growing_transfer_of_common h) _)

theorem fair_growing_transfer : fairLimit growingTransfer :=
  fairTypical.mono (P := growingCommon) (Q := growingTransfer)
    fair_growing_common (fun _ _ h => growing_transfer_of_common h)

end RandomKripke
