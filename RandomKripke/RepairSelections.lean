import RandomKripke.RepairOverlap

/-! Each slot has b candidate vertices. For any fixed first selection,
the sum over second selections of Q per matching slot is bounded by
(b+Q)^length. Repeated indices are excluded only from the list of slots. -/

namespace RandomKripke

variable {b : Nat} {I : Type} [DecidableEq I]

def writeSlot (i : I) (v : Fin b) (s : I → Fin b) (j : I) := if j = i then v else s j

def selections (z : Fin b) : List I → List (I → Fin b)
  | [] => [fun _ => z]
  | i::l => (List.finRange b).flatMap (fun v => (selections z l).map (writeSlot i v))

theorem selections_length (z : Fin b) (l : List I) :
    (selections z l).length = b^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [selections,List.length_flatMap,List.length_cons,Nat.pow_succ']
    simp only [List.length_map,ih]
    simpa only [List.length_finRange,tally] using tally_const (List.finRange b) (b^l.length)

theorem charge_one_slot (Q : Nat) (x : Fin b) :
    tally (List.finRange b) (fun y => Q^mark (x = y)) ≤ b+Q := by
  have aux (l : List (Fin b)) (hl : l.Nodup) :
      tally l (fun y => Q^mark (x = y)) ≤ l.length+Q := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons y l ih =>
      obtain ⟨hy,hn⟩ := List.nodup_cons.mp hl
      rw [tally_cons,List.length_cons]
      by_cases e : x = y
      · subst y
        have eq : tally l (fun y => Q^mark (x = y)) ≤ tally l (fun _ => 1) := by
          apply tally_mono
          intro z hz
          have h : x ≠ z := fun er => hy (er.symm ▸ hz)
          simp [mark,h]
        rw [tally_const,Nat.mul_one] at eq
        rw [show mark (x=x) = 1 by simp [mark],Nat.pow_one]
        omega
      · rw [show mark (x=y) = 0 by simp [mark,e],Nat.pow_zero]
        have := ih hn
        omega
  simpa only [List.length_finRange] using aux _ (List.nodup_finRange b)

noncomputable def agreements (l : List I) (s t : I → Fin b) :=
  tally l (fun i => mark (s i = t i))

theorem agreement_write (i : I) (v : Fin b) (l : List I) (hi : i ∉ l) (s t : I → Fin b) :
    agreements (i::l) s (writeSlot i v t) = mark (s i = v) + agreements l s t := by
  unfold agreements
  rw [tally_cons,show writeSlot i v t i = v by simp [writeSlot]]
  apply congrArg (fun w => mark (s i = v) + w)
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  simp [writeSlot,ne]

theorem agreement_sum (z : Fin b) (s : I → Fin b) (Q : Nat) (l : List I)
    (hl : l.Nodup) :
    tally (selections z l) (fun t => Q^agreements l s t) ≤ (b+Q)^l.length := by
  induction l with
  | nil => simp [selections,agreements,tally]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [selections,tally_flat,List.length_cons,Nat.pow_succ']
    simp only [tally_map,agreement_write _ _ _ hi,Nat.pow_add,tally_mul]
    apply Nat.le_trans _ (Nat.mul_le_mul (charge_one_slot Q (s i)) (ih hn))
    rw [Nat.mul_comm,← tally_mul]
    apply tally_mono
    intro j _
    exact Nat.le_of_eq (Nat.mul_comm _ _)

theorem power_dilution (b Q k : Nat) (hb : 0 < b) (h : 2*k*Q ≤ b) :
    (b+Q)^k ≤ 2*b^k := by
  have aux (s : Nat) :
      b*(b+Q)^s ≤ b*b^s + s*Q*(b+Q)^s := by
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
  have hi := aux k
  have hl := Nat.mul_le_mul_right ((b+Q)^k) h
  rw [Nat.mul_assoc 2 k,Nat.mul_assoc 2] at hl
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.mul_left_comm b 2]
  omega

theorem agreement_factor (z : Fin b) (s : I → Fin b) (H : Nat) (l : List I)
    (hl : l.Nodup) (hb : 2*l.length*2^H ≤ b) :
    tally (selections z l) (fun t => 2^(H*agreements l s t)) ≤
      2*(selections z l).length := by
  simp only [Nat.pow_mul,selections_length]
  exact Nat.le_trans (agreement_sum z s _ l hl)
    (power_dilution _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt) hb)

end RandomKripke
