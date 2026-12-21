import RandomKripke.RulePrune

/-! Actual rows survive every pruning step. One common successor
witnesses the total hit mask and belongs to every hit mask. -/
namespace RandomKripke
open ProfileRules

variable {n : Nat} {R : Fin n → Fin n → Prop} {P : Fin 3 → Fin n → Prop}
  {M H : Fin n → Fin 8} {r : Nat}

structure RowEncoding (R : Fin n → Fin n → Prop) (P : Fin 3 → Fin n → Prop)
    (M H : Fin n → Fin 8) : Prop where
  mem : ∀ x i, P i x ↔ digitBit (M x) i
  hit : ∀ x i, reaches R (P i) x ↔ digitBit (H x) i

def hasRows (r : Nat) (M H : Fin n → Fin 8) :=
  ∀ x, r.testBit (ruleIndex (M x) (H x)) = true

theorem encode_rows (sat : satisfies (ruleBits r) R P) :
    ∃ M H, RowEncoding R P M H ∧ hasRows r M H := by
  have ex (x : Fin n) : ∃ p : Fin 8 × Fin 8,
      (∀ i, P i x ↔ digitBit p.1 i) ∧ (∀ i, reaches R (P i) x ↔ digitBit p.2 i) ∧
      r.testBit (ruleIndex p.1 p.2) = true := by
    obtain ⟨m,h,a,b,c⟩ := sat x
    exact ⟨(m,h),a,b,c⟩
  let f := fun x => Classical.choose (ex x)
  have e := fun x => Classical.choose_spec (ex x)
  exact ⟨fun x => (f x).1,fun x => (f x).2,⟨fun x => (e x).1,fun x => (e x).2.1⟩,
    fun x => (e x).2.2⟩

theorem total_row (reg : logRegular 3 n R) (P : Fin 3 → Fin n → Prop) :
    ∃ z, (∀ i, (∃ x, P i x) → reaches R (P i) z) ∧
      ∀ x i, P i z → reaches R (P i) x := by
  obtain ⟨a,la,miss⟩ := representative_list (fun i x => ¬ reaches R (P i) x)
  obtain ⟨b,lb,present⟩ := representative_list P
  obtain ⟨z,_,e,f⟩ := fan_request reg.2.2.1 reg.2.1 a b la
    (Nat.le_trans (Nat.add_le_add_right lb 3) reg.1) (fun _ => True)
  refine ⟨z,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,px⟩ := present i hi
    exact ⟨x,(f x hx).mpr trivial,px⟩
  intro x i pz
  apply Classical.byContradiction
  intro no
  obtain ⟨y,hy,my⟩ := miss i ⟨x,no⟩
  exact my ⟨z,e y hy,pz⟩

theorem keep_hit (enc : RowEncoding R P M H) (live : hasRows r M H) (h : Fin 8) :
    hasRows (trimHit r h) M H := by
  intro x
  unfold trimHit
  split
  · exact live x
  next no =>
    have ne : h ≠ H x := by
      rintro rfl
      apply no
      rw [List.all_eq_true]
      intro b hb
      obtain ⟨i,hi,required⟩ := required_rows_bits _ b hb
      obtain ⟨y,e,py⟩ := (enc.hit x i).mpr hi
      have yes := required (M y) (H y) ((enc.mem y i).mp py)
        (fun j hj => (enc.hit x j).mp ⟨y,e,(enc.mem y j).mpr hj⟩)
      have bit : (r &&& b).testBit (ruleIndex (M y) (H y)) = true := by
        simp only [Nat.testBit_and,live y,yes,Bool.and_true]
      apply bne_iff_ne.mpr
      intro zero
      simp [zero] at bit
    simp only [Nat.testBit_and,other_hits_bits _ _ _ ne,live x,Bool.and_true]

theorem keep_sweep (enc : RowEncoding R P M H) (live : hasRows r M H)
    (l : List (Fin 8)) : hasRows (l.foldl trimHit r) M H := by
  induction l generalizing r with
  | nil => exact live
  | cons h l ih => exact ih (keep_hit enc live h)

theorem keep_rows (enc : RowEncoding R P M H) (live : hasRows r M H)
    (z : Fin n) (top : ∀ i, (∃ x, P i x) → reaches R (P i) z)
    (common : ∀ x i, P i z → reaches R (P i) x) :
    hasRows (pruneRows r (H z) (M z)) M H := by
  unfold pruneRows
  apply keep_sweep enc
  apply keep_sweep enc
  apply keep_sweep enc
  apply keep_sweep enc
  intro x
  have a := total_filter_bits (H z) (M x) (H x)
    (fun i h => (enc.hit z i).mp (top i ⟨x,(enc.mem x i).mpr h⟩)) (by
      intro i h
      obtain ⟨y,_,py⟩ := (enc.hit x i).mpr h
      exact (enc.hit z i).mp (top i ⟨y,py⟩))
  have b := centre_filter_bits (M z) (M x) (H x)
    (fun i h => (enc.hit x i).mp (common x i ((enc.mem z i).mpr h)))
  simp only [Nat.testBit_and,a,b,live x,Bool.and_true]

theorem absent_row_bits (live : hasRows r M H) {b : Nat} (absent : r &&& b = 0)
    (x : Fin n) : b.testBit (ruleIndex (M x) (H x)) = false := by
  have eq := congrArg (fun a : Nat => a.testBit (ruleIndex (M x) (H x))) absent
  simpa only [Nat.testBit_and,live x,Bool.true_and,Nat.zero_testBit] using eq

theorem forced_kernel (enc : RowEncoding R P M H) (live : hasRows r M H)
    (z : Fin n) (i : Fin 3) (bad : r &&& breakKernel i = 0) : missedCycle R 1 := by
  have eq (x) : P i x ↔ ¬ reaches R (P i) x :=
    (enc.mem x i).trans ((break_kernel_bits i _ _ (absent_row_bits live bad x)).trans
      (not_congr (enc.hit x i).symm))
  have ex : ∃ x, P i x := by
    apply Classical.byContradiction
    intro no
    exact no ⟨z,(eq z).mpr (fun ⟨y,_,py⟩ => no ⟨y,py⟩)⟩
  exact ⟨fun _ => P i,fun _ => ex,fun j k ne => False.elim (ne (Subsingleton.elim j k)),
    fun _ x => eq x⟩

theorem forced_pair (enc : RowEncoding R P M H) (live : hasRows r M H)
    (z : Fin n) (a : digitBit (H z) 0) (b : digitBit (H z) 1)
    (bad : r &&& breakPair = 0) : loosePair R (P 0) (P 1) := by
  obtain ⟨x,_,px⟩ := (enc.hit z 0).mpr a
  obtain ⟨y,_,py⟩ := (enc.hit z 1).mpr b
  have facts (v) := break_pair_bits _ _ (absent_row_bits live bad v)
  simp only [← enc.mem,← enc.hit] at facts
  exact ⟨⟨x,px⟩,⟨y,py⟩,fun v => (facts v).1,fun v => (facts v).2.1,
    fun v => (facts v).2.2.1,fun v => (facts v).2.2.2⟩

theorem surviving_rows (sat : satisfies (ruleBits r) R P) (reg : logRegular 3 n R)
    (no : ¬ missedCycle R 1) (free : ¬ ∃ A B, loosePair R A B) :
    ∃ u k, ruledOut r u k = false ∧ satisfies (ruleBits (pruneRows r u k)) R P := by
  obtain ⟨z,top,common⟩ := total_row reg P
  obtain ⟨m,h,enc,live⟩ := encode_rows sat
  have kept := keep_rows enc live z top common
  refine ⟨h z,m z,?_,fun x => ⟨m x,h x,enc.mem x,enc.hit x,kept x⟩⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [ruledOut,live z,kept z,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.any_eq_true,beq_iff_eq,Bool.and_eq_true] at bad
  rcases bad with ⟨i,_,kernel⟩|⟨⟨a,b⟩,pair⟩
  · exact no (forced_kernel enc kept z i kernel)
  exact free ⟨_,_,forced_pair enc kept z a b pair⟩

def pruneRegular : LabelledEvent := fun n R => logRegular 3 n R ∧
  ¬ missedCycle R 1 ∧ ¬ ∃ A B, loosePair R A B

theorem fair_prune_regular : fairLimit pruneRegular :=
  fairTypical.meet (P := logRegular 3)
      (Q := fun _ R => ¬ missedCycle R 1 ∧ ¬ ∃ A B, loosePair R A B)
      (fair_log_regular 3) (fairTypical.meet (P := fun _ R => ¬ missedCycle R 1)
        (Q := fun _ R => ¬ ∃ A B, loosePair R A B) (fair_missed_cycle 1 (by decide))
        fair_no_loose_pair)

theorem fair_all_excluded :
    fairLimit (fun _ R => ∀ r, excludedRule r = true → ¬ ∃ P, satisfies (ruleBits r) R P) := by
  apply fairTypical.mono (P := pruneRegular)
    (Q := fun _ R => ∀ r, excludedRule r = true → ¬ ∃ P, satisfies (ruleBits r) R P)
    fair_prune_regular
  rintro n R h r check ⟨Q,sat⟩
  obtain ⟨u,k,ok,_⟩ := surviving_rows sat h.1 h.2.1 h.2.2
  have bad : ruledOut r u k = true :=
    List.all_eq_true.mp (List.all_eq_true.mp check u (List.mem_finRange _)) k (List.mem_finRange _)
  simp [ok] at bad

theorem fair_excluded_rule (check : excludedRule r = true) :
    fairLimit (fun _ R => ¬ ∃ P, satisfies (ruleBits r) R P) :=
  fairTypical.mono (P := fun _ R => ∀ r, excludedRule r = true → ¬ ∃ P, satisfies (ruleBits r) R P)
    (Q := fun _ R => ¬ ∃ P, satisfies (ruleBits r) R P) fair_all_excluded (fun _ _ h => h r check)

theorem excluded_no_image (check : excludedRule r = true) : ¬ ruleImage (ruleBits r) := by
  rintro ⟨_,D,pos,Q,sat⟩
  apply pos
  apply fairTypical.mono (P := fun _ R => ¬ ∃ P, satisfies (ruleBits r) R P)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R D f) (fair_excluded_rule check)
  rintro _ _ no ⟨_,onto⟩
  exact no ⟨_,shadow_rule_pullback onto sat⟩

theorem residual_27 : fairLimit (fun _ R => ¬ ∃ P, satisfies (ruleBits 0x0f1b1d89025b301e) R P) :=
  fair_excluded_rule (by decide +kernel)

end RandomKripke
