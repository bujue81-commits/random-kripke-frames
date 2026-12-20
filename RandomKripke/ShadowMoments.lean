import RandomKripke.ShadowCount

/-! A version of the partial/completed moment argument with vanishing loss. -/
namespace RandomKripke
variable {n m a b : Nat}

theorem shadow_dilution (b Q r T : Nat) (pos : 0 < b) (room : (T+1)*r*Q ≤ b) :
    T*(b+Q)^r ≤ (T+1)*b^r := by
  have aux (s : Nat) : b*(b+Q)^s ≤ b*b^s + s*Q*(b+Q)^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      calc
        _ = b*(b*(b+Q)^s) + Q*(b*(b+Q)^s) := by
          rw [Nat.pow_succ',Nat.add_mul,Nat.mul_add]
          ac_rfl
        _ ≤ b*(b*b^s+s*Q*(b+Q)^s) + Q*(b*(b+Q)^s) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.le_refl _)
        _ ≤ b*(b*b^s+s*Q*(b+Q)^s) + Q*(b*(b+Q)^s) +
            (s*Q*Q*(b+Q)^s + Q*Q*(b+Q)^s) := Nat.le_add_right _ _
        _ = _ := by rw [Nat.pow_succ' (m := b),Nat.pow_succ' (m := b+Q)]; grind
  have h := Nat.mul_le_mul_left (T+1) (aux r)
  rw [Nat.mul_add (T+1),Nat.mul_left_comm (T+1) b, Nat.mul_left_comm (T+1) b,
    ← Nat.mul_assoc (T+1) (r*Q),← Nat.mul_assoc (T+1) r] at h
  have low := Nat.mul_le_mul_right ((b+Q)^r) room
  rw [Nat.succ_mul T ((b+Q)^r),Nat.mul_add b] at h
  exact Nat.le_of_mul_le_mul_left (by omega) pos

theorem shadow_penalty {α : Type} (l : List α) (C : α → FairWord n → Prop)
    (target : FairWord n → Prop) (good : ∀ i ∈ l, ∀ w, C i w → target w)
    (D : Nat) (w : FairWord n) :
    2*l.length*D*witnessesAt l C w ≤
      D^2*(witnessesAt l C w)^2 + l.length^2*mark (target w) := by
  by_cases ht : target w
  · have h := variable_square (D*witnessesAt l C w) l.length
    rw [Nat.mul_pow] at h
    rw [show mark (target w) = 1 by simp [mark,ht],Nat.mul_one]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h
  have hz : witnessesAt l C w ≤ tally l (fun _ => 0) := by
    apply tally_mono
    intro i hi
    have hh : ¬ C i w := fun h => ht (good i hi w h)
    simp [mark,hh]
  rw [tally_const,Nat.mul_zero] at hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero]
  exact Nat.zero_le _

theorem shadow_moments {α : Type} (l : List α) (hl : 0 < l.length) (D T : Nat)
    (A C : α → FairWord n → Prop) (target : FairWord n → Prop)
    (sub : ∀ i ∈ l, ∀ w, C i w → A i w)
    (good : ∀ i ∈ l, ∀ w, C i w → target w)
    (first : ∀ i ∈ l, T * wordCount n ≤ T*D*eventCount (C i) + 3*wordCount n)
    (second : ∀ i ∈ l, T*D^2 * tally l (fun j =>
        eventCount (fun w => A i w ∧ A j w)) ≤ (T+1)*l.length*wordCount n) :
    T * eventCount (fun w => ¬ target w) ≤ 7 * wordCount n := by
  have bound := tally_mono (List.finRange (wordCount n))
    (fun w _ => shadow_penalty l C target good D w)
  rw [tally_add,tally_mul,tally_mul,tally_mul,witness_first,witness_second,sum_words] at bound
  have low := tally_mono l first
  rw [tally_const,tally_add,tally_mul,tally_const] at low
  have high (i : α) (hi : i ∈ l) :
      T*D^2*tally l (fun j => eventCount (fun w => C i w ∧ C j w)) ≤
        (T+1)*l.length*wordCount n := by
    apply Nat.le_trans _ (second i hi)
    apply Nat.mul_le_mul_left
    apply tally_mono
    intro j hj
    exact event_mono (fun w h => ⟨sub i hi w h.1,sub j hj w h.2⟩)
  have upper := tally_mono l high
  rw [tally_mul,tally_const] at upper
  have bnd := Nat.mul_le_mul_left T bound
  rw [Nat.mul_add T,← Nat.mul_assoc T (D^2)] at bnd
  have combined := Nat.le_trans bnd (Nat.add_le_add upper (Nat.le_refl _))
  have big := Nat.mul_le_mul_left (2*l.length) low
  rw [Nat.mul_add,← Nat.mul_assoc (2*l.length) (T*D),
    show 2*l.length*(T*D) = T*(2*l.length*D) by ac_rfl,Nat.mul_assoc T (2*l.length*D)] at big
  have h := Nat.le_trans big (Nat.add_le_add combined (Nat.le_refl _))
  let c := l.length^2
  let W := wordCount n
  have total : eventCount target + eventCount (fun w => ¬ target w) = W := by
    simpa [W,event_all (p := fun _ : FairWord n => True) (by simp)] using
      event_split (fun _ : FairWord n => True) target
  rw [show 2*l.length*(l.length*(T*wordCount n)) = 2*(c*(T*W)) by
        unfold c W; rw [Nat.pow_two]; ac_rfl,
      show l.length*((T+1)*l.length*wordCount n) = c*((T+1)*W) by
        unfold c W; rw [Nat.pow_two]; ac_rfl,
      show T*(l.length^2*eventCount target) = c*(T*eventCount target) by unfold c; ac_rfl,
      show 2*l.length*(l.length*(3*wordCount n)) = 6*(c*W) by
        unfold c W; rw [Nat.pow_two,show 6=2*3 by decide]; ac_rfl,
      Nat.succ_mul T W,Nat.mul_add c] at h
  have sum := congrArg (fun v => c*(T*v)) total
  simp only [Nat.mul_add] at sum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c from Nat.pow_pos hl)
  change _ ≤ c*(7*W)
  rw [Nat.mul_left_comm c 7]
  omega

structure ShadowRoom (n m a b H T : Nat) : Prop where
  pos : 0 < a
  room : 2^(a+1)*(2*a) + (m*a+a+1) ≤ n
  first : T*(m*a*m) ≤ 2^a
  pair : T*(n*((2*m+1)*(2*m+1))) ≤ 2^(2*a)
  overlap : a*(2*m-1) ≤ m*H
  pools : (T+1)*(m*a)*2^H ≤ b

variable {H T : Nat} (P : PoolLayout n m a b) (E : Omissions m)

theorem shadow_first (sp : shadowSparse E) (r : ShadowRoom n m a b H T)
    (s : Selection m a b) :
    T * wordCount n ≤ T*shadowDenom E a*eventCount (shadowReady P s E) + 3*wordCount n := by
  let p := shadowStart P E s
  let f := shadowInternal P s E
  let g := shadowDouble P s
  let h := shadowHole P s
  have scale (D t : Nat) (u : FairWord n → Prop) (room : T*t ≤ D) (pos : 0 < D)
      (le : D*eventCount (fun w => p w ∧ u w) ≤ t*eventCount p) :
      T*eventCount (fun w => p w ∧ u w) ≤ eventCount p := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ le)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ room)
  have low := scale _ _ f r.first (Nat.two_pow_pos _) (shadow_internal_count P s E)
  have dbl := scale _ _ g r.pair (Nat.two_pow_pos _) (shadow_double_count P s E)
  have q : T*(n*(2*m+1)) ≤ 2^(2*a) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by rw [Nat.mul_succ]; omega : 2*m+1 ≤ (2*m+1)*(2*m+1)))) r.pair
  have gap := scale _ _ h q (Nat.two_pow_pos _) (shadow_hole_count P s E r.room)
  have lim : T*eventCount (fun w => p w ∧ (f w ∨ g w ∨ h w)) ≤ 3*eventCount p := by
    simp only [and_or_left]
    have u := event_union (fun w => p w ∧ f w) (fun w => p w ∧ g w ∨ p w ∧ h w)
    have v := event_union (fun w => p w ∧ g w) (fun w => p w ∧ h w)
    have le := Nat.mul_le_mul_left T (Nat.le_trans u (Nat.add_le_add_left v _))
    rw [Nat.mul_add,Nat.mul_add] at le
    omega
  have total := congrArg (fun i => T*i) (event_split p (fun w => f w ∨ g w ∨ h w))
  rw [Nat.mul_add] at total
  have all : T*eventCount p ≤ T*eventCount (shadowReady P s E) + 3*eventCount p := by
    unfold shadowReady
    unfold f g h p at *
    omega
  rw [← shadow_start_count P E sp s,Nat.mul_left_comm T,Nat.mul_comm T (shadowDenom E a),
    Nat.mul_assoc,Nat.mul_left_comm 3,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ all

theorem shadow_second (sp : shadowSparse E) (hm : 0 < m) (r : ShadowRoom n m a b H T)
    (z : Fin b) (s : Selection m a b) :
    T*(shadowDenom E a)^2 * tally (selections z (slots m a)) (fun t =>
      eventCount (fun w => shadowStart P E s w ∧ shadowStart P E t w)) ≤
        (T+1)*(selections z (slots m a)).length*wordCount n := by
  rw [Nat.mul_assoc,← tally_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (tally_mono _
    (fun t _ => shadow_pair_bound P E sp hm s t H r.overlap)))
  rw [tally_mul,Nat.mul_left_comm,Nat.mul_comm _ (wordCount n)]
  apply Nat.mul_le_mul_left
  simp only [Nat.pow_mul,selections_length]
  apply Nat.le_trans (Nat.mul_le_mul_left T (agreement_sum z s _ _ (slots_nodup _ _)))
  exact shadow_dilution _ _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt)
    (by rw [slots_length]; exact r.pools)

end RandomKripke
