import RandomKripke.RuleExclusion

/-! The eight remaining representatives in the old two-flag group
reduce to five rules, on the same valuations and on every positive image. -/
namespace RandomKripke
open ProfileRules

def prunesTo (r t : Nat) :=
  ((t &&& r) == t) && (List.finRange 8).all fun u => (List.finRange 8).all fun k =>
    ruledOut r u k || ((pruneRows r u k &&& t) == pruneRows r u k)

def eightReductions : List (Nat × Nat) :=
  [(0x0abf0b8f02fb00ba,0x00b5018500f100b0),
   (0x0e0fcfaf020a00de,0x0001c1a1000000d0),
   (0x1f1b1d89125b300e,0x1010108010503000),
   (0x1f1b1d89135b3106,0x1010108010503000),
   (0x1f1b1f8b125b300c,0x1010108010503000),
   (0x1f1b1f8b135b3104,0x1010108010503000),
   (0x2faf0e6f04000cbe,0x0181004100000090),
   (0x6e0e4fef020a00de,0x200001a100000090)]

set_option maxHeartbeats 4000000 in
theorem eight_reductions_check : eightReductions.all (fun p => prunesTo p.1 p.2) = true :=
  by decide +kernel

variable {n : Nat} {R : Fin n → Fin n → Prop} {P : Fin 3 → Fin n → Prop} {r t : Nat}

theorem satisfy_more (sub : r &&& t = r) (sat : satisfies (ruleBits r) R P) :
    satisfies (ruleBits t) R P := by
  intro x
  obtain ⟨m,h,mx,hx,ok⟩ := sat x
  refine ⟨m,h,mx,hx,?_⟩
  have eq := congrArg (fun b : Nat => b.testBit (8*m.val+h.val)) sub
  simpa only [Nat.testBit_and,ok,Bool.true_and] using eq

theorem prune_iff (reg : pruneRegular n R) (check : prunesTo r t = true) :
    satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P := by
  obtain ⟨sub,all⟩ := Bool.and_eq_true _ _ |>.mp check
  refine ⟨?_,satisfy_more (beq_iff_eq.mp sub)⟩
  intro sat
  obtain ⟨u,k,ok,kept⟩ := surviving_rows sat reg.1 reg.2.1 reg.2.2
  have good := List.all_eq_true.mp (List.all_eq_true.mp all u (List.mem_finRange _))
    k (List.mem_finRange _)
  simp only [ok,Bool.false_or,beq_iff_eq] at good
  exact satisfy_more good kept

theorem fair_prune_iff : fairLimit (fun _ R => ∀ r t, prunesTo r t = true →
    ∀ P, satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P) :=
  fairTypical.mono (P := pruneRegular)
    (Q := fun _ R => ∀ r t, prunesTo r t = true →
      ∀ P, satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P)
    fair_prune_regular (fun _ _ reg _ _ check _ => prune_iff reg check)

theorem reflect_rule {m : Nat} {D : Fin m → Fin m → Prop}
    {f : Fin m → Fin n} (onto : mapsOnto D R f) {g : Rule 3}
    (sat : satisfies g D (fun i x => P i (f x))) : satisfies g R P := by
  intro y
  obtain ⟨x,rfl⟩ := onto.1 y
  have hits : (fun i => reaches R (P i) (f x)) =
      (fun i => reaches D (fun z => P i (f z)) x) := by
    funext i
    apply propext
    constructor
    · rintro ⟨v,e,p⟩
      obtain ⟨z,h,rfl⟩ := (onto.2 _ _).mp e
      exact ⟨z,h,p⟩
    rintro ⟨z,h,p⟩
    exact ⟨_,(onto.2 _ _).mpr ⟨z,h,rfl⟩,p⟩
  rw [hits]
  exact sat x

theorem positive_prune_iff (pos : positiveImage R) (check : prunesTo r t = true) :
    satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P := by
  have sub := (Bool.and_eq_true _ _).mp check
  refine ⟨?_,satisfy_more (beq_iff_eq.mp sub.1)⟩
  intro sat
  apply Classical.byContradiction
  intro no
  apply pos
  apply fairTypical.mono (P := pruneRegular) (Q := fun _ D => ¬ ∃ f, mapsOnto D R f)
    fair_prune_regular
  rintro _ D reg ⟨f,onto⟩
  exact no (reflect_rule onto ((prune_iff reg check).mp (shadow_rule_pullback onto sat)))

theorem eight_positive_iff (pos : positiveImage R) (member : (r,t) ∈ eightReductions) :
    satisfies (ruleBits r) R P ↔ satisfies (ruleBits t) R P :=
  positive_prune_iff pos (List.all_eq_true.mp eight_reductions_check (r,t) member)

end RandomKripke
