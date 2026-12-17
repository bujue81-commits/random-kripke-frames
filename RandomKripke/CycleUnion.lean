import RandomKripke.CycleEnvelope
import RandomKripke.MissedColumns

/-! Finite sums for the first moment, including enumeration of all
subsets and a union bound for indexed assignments of subsets. -/

namespace RandomKripke

def subLists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::l => subLists l ++ (subLists l).map (List.cons x)

theorem filtered_choice {α : Type} (p : α → Bool) (l : List α) :
    l.filter p ∈ subLists l := by
  induction l with
  | nil => simp [subLists]
  | cons x l ih =>
    rw [List.filter_cons,subLists,List.mem_append]
    split
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inl ih

theorem choices_pos {n k : Nat} (h : k ≤ n) : 0 < subChoices n k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega]; decide
  | succ n ih =>
    cases k with
    | zero => simp [subChoices]
    | succ k =>
      rw [subChoices]
      have := ih (k := k) (by omega)
      omega

theorem shift_choices (n : Nat) (f : Nat → Nat) :
    prefixSum (fun k => subChoices (n+1) k * f k) (n+2) =
      prefixSum (fun k => subChoices n k * f k) (n+1) +
      prefixSum (fun k => subChoices n k * f (k+1)) (n+1) := by
  have h (s : Nat) :
      prefixSum (fun k => subChoices (n+1) k * f k) (s+1) =
      prefixSum (fun k => subChoices n k * f k) (s+1) +
      prefixSum (fun k => subChoices n k * f (k+1)) s := by
    induction s with
    | zero => cases n <;> simp [prefixSum,subChoices]
    | succ s ih =>
      rw [prefixSum,ih,prefixSum.eq_2 (fun k => subChoices n k * f k) (s+1),
        prefixSum.eq_2 (fun k => subChoices n k * f (k+1)) s,
        subChoices.eq_4 n s,Nat.add_mul]
      omega
  rw [h,prefixSum.eq_2 (fun k => subChoices n k * f k) (n+1),
    choices_above (by omega : n < n+1),Nat.zero_mul,Nat.add_zero]

theorem sublist_weights {α : Type} (l : List α) (f : Nat → Nat) :
    ((subLists l).map (fun s => f s.length)).sum =
      prefixSum (fun k => subChoices l.length k * f k) (l.length+1) := by
  induction l generalizing f with
  | nil => simp [subLists,prefixSum,subChoices]
  | cons x l ih =>
    rw [subLists,List.map_append,List.sum_append,List.map_map,List.length_cons,
      shift_choices,ih]
    exact congrArg _ (ih (fun k => f (k+1)))

theorem event_many {n : Nat} {α : Type} (l : List α) (P : α → FairWord n → Prop)
    (D C : Nat) (weight : α → Nat)
    (h : ∀ x ∈ l, D * eventCount (P x) ≤ C * weight x) :
    D * eventCount (fun w => ∃ x ∈ l, P x w) ≤ C * (l.map weight).sum := by
  induction l with
  | nil =>
    rw [event_none (by simp),Nat.mul_zero]
    exact Nat.zero_le _
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.sum_cons,Nat.mul_add]
    have he : (fun w => ∃ y ∈ x::l, P y w) = fun w => P x w ∨ ∃ y ∈ l, P y w := by
      funext w
      simp
    rw [he]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (event_union _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add hx ht

theorem assignment_count {n : Nat} {I : Type} [DecidableEq I] {α : Type} [Inhabited α]
    (l : List I) (nd : l.Nodup) (opts : List α) (D C : Nat) (weight : α → Nat)
    (P : (I → α) → FairWord n → Prop)
    (localP : ∀ f g, (∀ i ∈ l, f i = g i) → ∀ w, P f w → P g w)
    (h : ∀ f, D * eventCount (P f) ≤ C * (l.map (fun i => weight (f i))).prod) :
    D * eventCount (fun w => ∃ f, (∀ i ∈ l, f i ∈ opts) ∧ P f w) ≤
      C * (opts.map weight).sum^l.length := by
  induction l generalizing P C with
  | nil =>
    have hd := h (fun _ => default)
    simp only [List.map_nil,List.prod_nil,List.length_nil,Nat.pow_zero] at hd ⊢
    apply Nat.le_trans _ hd
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨f,_,hp⟩
    exact localP f _ (by simp) w hp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    let put := fun (z : α) (f : I → α) (j : I) => if j = i then z else f j
    let Q := fun z w => ∃ f, (∀ j ∈ l, f j ∈ opts) ∧ P (put z f) w
    have hz (z : α) (_ : z ∈ opts) :
        D * eventCount (Q z) ≤ C * (opts.map weight).sum^l.length * weight z := by
      rw [Nat.mul_right_comm]
      apply ih hl (C*weight z) (fun f => P (put z f))
      · intro f g hfg w
        apply localP
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hmem
        · simp [put]
        · simp [put,hfg j hmem]
      · intro f
        have ht := h (put z f)
        have eq : l.map (fun j => weight (put z f j)) = l.map (fun j => weight (f j)) := by
          apply List.map_congr_left
          intro j hj
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          simp [put,ne]
        rw [List.map_cons,List.prod_cons,eq,show put z f i = z by simp [put],
          ← Nat.mul_assoc] at ht
        exact ht
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    apply Nat.le_trans _ (event_many opts Q D _ weight hz)
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨f,hf,hp⟩
    refine ⟨f i,hf i (by simp),f,fun j hj => hf j (List.mem_cons_of_mem _ hj),?_⟩
    rw [show put (f i) f = f by funext j; simp [put]; grind]
    exact hp

def arrivalBound (n t b : Nat) :=
  (8 * distanceFactor t b^2 * wordCount n) / subChoices n b

def departureBound (n t a : Nat) := 2^(n-gapSize t a)

def fibreCost (n t b : Nat) := departureBound n t b * arrivalBound n t b

theorem transition_bound (n a b t D : Nat) (ha : 0 < a) (hb : 0 < b)
    (h1 : a ≤ n) (h2 : b ≤ n) (hd : 1 ≤ D) (ht : 4*D*D+2*D ≤ t)
    (lo : t*2^t ≤ n) (hi : n < (t+1)*2^(t+1)) (tn : t ≤ n) :
    D*2^n*transitionWords n a b ≤ departureBound n t a * arrivalBound n t b := by
  have h := bin_envelope n a b t D ha hb hd ht lo hi
  have z : D*2^gapSize t a*transitionWords n a b ≤ arrivalBound n t b := by
    apply (Nat.le_div_iff_mul_le (choices_pos h2)).mpr
    calc
      _ = 2^((n-a)*n)*(D*2^gapSize t a*binWeight (2^a-1) n b) := by
        unfold transitionWords binWeight
        ac_rfl
      _ ≤ 2^((n-a)*n)*(8*distanceFactor t b^2*(2^a)^n) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.mul_left_comm,weight_rescale n a h1]
  have le : gapSize t a ≤ n := by unfold gapSize; omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left (departureBound n t a) z)
  apply Nat.le_of_eq
  rw [show 2^n = departureBound n t a * 2^gapSize t a by
    rw [departureBound,← Nat.pow_add,Nat.sub_add_cancel le]]
  ac_rfl

theorem fibre_sum (n t : Nat) (tn : t ≤ n) (ht : 0 < t) :
    ((subLists (List.finRange n)).map (fun s => fibreCost n t s.length)).sum ≤
      192 * 2^n * wordCount n := by
  rw [sublist_weights,List.length_finRange]
  have point (b : Nat) : subChoices n b * fibreCost n t b ≤
      (8*wordCount n) * sizeCost n t b := by
    unfold fibreCost arrivalBound
    rw [Nat.mul_left_comm, Nat.mul_comm (subChoices n b)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    exact Nat.le_of_eq (by unfold sizeCost departureBound; ac_rfl)
  apply Nat.le_trans (prefix_mono _ (fun b _ => point b))
  rw [prefix_scale]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (cost_sum n t tn ht))
  exact Nat.le_of_eq (by rw [show 192 = 8*24 by decide]; ac_rfl)

end RandomKripke
