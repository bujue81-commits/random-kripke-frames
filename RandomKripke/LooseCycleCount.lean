import RandomKripke.ShadowMoments
import RandomKripke.MissedCycleLimit

/-! Allow a row to miss both sets in a disjoint missed two-cycle.
The cost of this relaxation is bounded when both sets are sufficiently large. -/
namespace RandomKripke

variable {n : Nat} {A B : VertexSet n}

def looseRow (A B : VertexSet n) (x : Fin n) (w : FairWord n) :=
  (x ∈ B ↔ missesRow x A w) ∧ (x ∈ A ↔ missesRow x B w)

def loosePermit (A B : VertexSet n) (x : Fin n) (w : FairWord n) :=
  looseRow A B x w ∨ (missesRow x A w ∧ missesRow x B w)

def looseWeight (A B : VertexSet n) (x : Fin n) :=
  (if x ∈ B then 1 else 2^A.length-1) * (if x ∈ A then 1 else 2^B.length-1)

theorem loose_one_test (p : FairWord n → Prop) (x : Fin n) (S : VertexSet n)
    (nd : S.Nodup) (fresh : untouched p x S) (u : Prop) [Decidable u] :
    2^S.length * eventCount (fun w => p w ∧ (u ↔ missesRow x S w)) =
      (if u then 1 else 2^S.length-1) * eventCount p := by
  by_cases h : u
  · simpa [h] using single_row_count p x S nd fresh
  simpa [h] using single_hit_count p x S nd fresh

theorem loose_pair_test (p : FairWord n → Prop) (x : Fin n)
    (na : A.Nodup) (nb : B.Nodup) (dis : ∀ y ∈ B, y ∉ A)
    (fa : untouched p x A) (fb : untouched p x B)
    (u v : Prop) [Decidable u] [Decidable v] :
    (2^A.length * 2^B.length) * eventCount (fun w =>
      p w ∧ ((u ↔ missesRow x A w) ∧ (v ↔ missesRow x B w))) =
      ((if u then 1 else 2^A.length-1)*(if v then 1 else 2^B.length-1)) * eventCount p := by
  have fresh : untouched (fun w => p w ∧ (u ↔ missesRow x A w)) x B := by
    intro y h w
    simp only [fb y h w,miss_stable (Or.inr (dis y h))]
  simp only [← and_assoc]
  rw [Nat.mul_assoc,loose_one_test _ _ _ nb fresh,Nat.mul_left_comm,loose_one_test _ _ _ na fa]
  ac_rfl

def looseRows (f : Fin n → FairWord n → Prop) (l : VertexSet n) (w : FairWord n) :=
  ∀ x ∈ l, f x w

theorem loose_count_list (na : A.Nodup) (nb : B.Nodup) (dis : ∀ y ∈ B, y ∉ A)
    (l : VertexSet n) (nd : l.Nodup) :
    (l.map (looseWeight A B)).prod * eventCount (looseRows (loosePermit A B) l) ≤
      (l.map (fun x => looseWeight A B x+1)).prod * eventCount (looseRows (looseRow A B) l) := by
  induction l with
  | nil => simp; exact event_mono (by simp [looseRows])
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    have stable (f : Fin n → FairWord n → Prop) (h : f = looseRow A B ∨ f = loosePermit A B)
        (S : VertexSet n) : untouched (looseRows f l) x S := by
      intro y _ w
      apply forall_congr'
      intro z
      by_cases mem : z ∈ l
      · have ne : x ≠ z := fun e => hx (e.symm ▸ mem)
        rcases h with rfl|rfl <;> simp only [loosePermit,looseRow,miss_stable (Or.inl ne)]
      simp [mem]
    let N := 2^A.length * 2^B.length
    let P := looseRows (loosePermit A B) l
    let Q := looseRows (looseRow A B) l
    have exactStep : N * eventCount (looseRows (looseRow A B) (x::l)) = looseWeight A B x * eventCount Q := by
      rw [show looseRows (looseRow A B) (x::l) = (fun w => Q w ∧ looseRow A B x w) from by
        funext w; simp [Q,looseRows,and_comm]]
      exact loose_pair_test Q x na nb dis (stable _ (.inl rfl) _) (stable _ (.inl rfl) _) _ _
    have step : N * eventCount (looseRows (loosePermit A B) (x::l)) ≤
        (looseWeight A B x + 1) * eventCount P := by
      have f := loose_pair_test P x na nb dis (stable _ (.inr rfl) _) (stable _ (.inr rfl) _)
      have h : N * eventCount (fun w => P w ∧ looseRow A B x w) =
          looseWeight A B x * eventCount P := f _ _
      have both : N * eventCount (fun w => P w ∧ (missesRow x A w ∧ missesRow x B w)) =
          eventCount P := by simpa [N] using f True True
      rw [show looseRows (loosePermit A B) (x::l) = (fun w => (P w ∧ looseRow A B x w) ∨
          (P w ∧ (missesRow x A w ∧ missesRow x B w))) from by
        funext w; simp only [P,looseRows,List.forall_mem_cons]; unfold loosePermit; grind]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (event_union _ _))
      rw [Nat.mul_add,h,both,Nat.add_mul,Nat.one_mul]
      exact Nat.le_refl _
    simp only [List.map_cons,List.prod_cons]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N from Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    have h := Nat.mul_le_mul_left ((looseWeight A B x+1)*looseWeight A B x) (ih hl)
    rw [Nat.mul_left_comm,Nat.mul_left_comm N _ (eventCount (looseRows (looseRow A B) (x::l))),exactStep]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    apply Nat.le_trans _ (Nat.le_trans h (Nat.le_of_eq (by unfold Q; ac_rfl)))
    exact Nat.le_of_eq (by unfold P; ac_rfl)

theorem loose_cost (l : VertexSet n) (q : Nat) (constant : ∀ x ∈ l, looseWeight A B x = q)
    (big : 2*l.length ≤ q) :
    0 < (l.map (looseWeight A B)).prod ∧
    (l.map (fun x => looseWeight A B x+1)).prod ≤ 2*(l.map (looseWeight A B)).prod := by
  have eq (f : Fin n → Nat) (v : Nat) (c : ∀ x ∈ l, f x = v) :
      (l.map f).prod = v^l.length := by
    clear constant big
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons,c x (by simp),ih (fun _ h => c _ (List.mem_cons_of_mem _ h)),
        List.length_cons,Nat.pow_succ']
  rw [eq _ q constant,eq _ (q+1) (fun x h => by rw [constant x h])]
  by_cases h : q = 0
  · simp [show l.length = 0 by omega]
  have pos : 0 < q := by omega
  exact ⟨Nat.pow_pos pos,by simpa using shadow_dilution q 1 l.length 1 pos (by omega)⟩

theorem loose_compare (na : A.Nodup) (nb : B.Nodup) (dis : ∀ y ∈ B, y ∉ A)
    (a : 2*A.length ≤ 2^A.length-1) (b : 2*B.length ≤ 2^B.length-1)
    (size : 2*n ≤ (2^A.length-1)*(2^B.length-1)) :
    eventCount (fun w => ∀ x, loosePermit A B x w) ≤
      8 * eventCount (fun w => ∀ x, looseRow A B x w) := by
  let C := (List.finRange n).filter fun x => decide (x ∉ A ∧ x ∉ B)
  have mem (x) : x ∈ C ↔ x ∉ A ∧ x ∉ B := by simp [C]
  have nc : C.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have nd : (A++B++C).Nodup := by
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨na,nb,fun _ h _ e eq => dis _ e (eq ▸ h)⟩,nc,?_⟩
    rintro x hx y hy rfl
    exact (List.mem_append.mp hx).elim (mem x |>.mp hy).1 (mem x |>.mp hy).2
  have ca := loose_cost (A := A) (B := B) A _ (fun x hx => by
    have h : x ∉ B := fun h => dis x h hx
    simp [looseWeight,hx,h]) a
  have cb := loose_cost (A := A) (B := B) B _ (fun x hx => by simp [looseWeight,hx,dis x hx]) b
  have cc := loose_cost (A := A) (B := B) C _ (fun x hx => by
    obtain ⟨p,q⟩ := (mem x).mp hx
    simp [looseWeight,p,q]) (Nat.le_trans (Nat.mul_le_mul_left _ (vertices_le _ nc)) size)
  have he (f : Fin n → FairWord n → Prop) :
      looseRows f (A++B++C) = (fun w => ∀ x, f x w) := by
    funext w
    have cover (x) : x ∈ A++B++C := by simp only [List.mem_append,mem]; grind
    exact propext ⟨fun h x => h x (cover x),fun h x _ => h x⟩
  have h := loose_count_list na nb dis _ nd
  simp only [List.map_append,List.prod_append,he] at h
  have m := Nat.mul_le_mul (Nat.mul_le_mul ca.2 cb.2) cc.2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos ca.1 cb.1) cc.1)
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_right _ m)
  exact Nat.le_of_eq (by rw [show 8 = 2*2*2 by decide]; ac_rfl)

end RandomKripke
