import RandomKripke.MissedCycleLimit
import RandomKripke.CentreTransfer

/-! Order-theoretic consequence of the uniform estimate. This branch of
the argument does not require the probability of a repaired-path image. -/

namespace RandomKripke

theorem typical_derivation (T : TypicalFrames) {axioms : Formula → Prop}
    (h : ∀ a, axioms a → typicalValidity T a) {a : Formula} (ha : Derives axioms a) :
    typicalValidity T a := by
  induction ha with
  | ax hax => exact h _ hax
  | @mp a b _ _ ia ib =>
    apply T.mono (P := fun _ R => valid R a ∧ valid R (.neg (.conj a (.neg b))))
      (Q := fun _ R => valid R b)
      (T.meet (P := fun _ R => valid R a) (Q := fun _ R => valid R (.neg (.conj a (.neg b)))) ia ib)
    intro _ _ hh v x
    exact Classical.byContradiction (fun hn => hh.2 v x ⟨hh.1 v x,hn⟩)
  | @sub a σ _ ih =>
    apply T.mono (P := fun _ R => valid R a)
      (Q := fun _ R => valid R (substitute σ a)) ih
    exact fun _ R hh v x => (substitution R v σ _ x).mpr (hh _ _)
  | @nec a _ ih =>
    apply T.mono (P := fun _ R => valid R a)
      (Q := fun _ R => valid R (.neg (.dia (.neg a)))) ih
    exact fun _ _ hh v _ ⟨y,_,hn⟩ => hn (hh v y)
  | @globalNec a _ ih =>
    apply T.mono (P := fun _ R => valid R a)
      (Q := fun _ R => valid R (.globalBox a)) ih
    exact fun _ _ hh v _ => hh v

theorem cycle_logic_fair {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (S : Nat → Prop) {a : Formula} (ha : cycleLogic (valid B) u S a) :
    fairLimit (fun _ R => valid R a) := by
  apply typical_derivation fairTypical _ ha
  rintro b (hv | ⟨j,hj,_,rfl⟩)
  · exact fair_base_validity ext hv
  · exact fairTypical.mono
      (P := fun _ R => ∀ m, 0 < m → ∀ useU, valid R (cycleSeparator useU m))
      (Q := fun _ R => valid R (cycleSeparator u j)) fair_cycle_family
      (fun _ _ h => h j (by omega) u)

def chooseLengths (S : Nat → Prop) (m : Nat) := S (m-2)

def intermediateLogic (B : Nat → Nat → Prop) (u : Bool) (S : Nat → Prop) :=
  cycleLogic (valid B) u (chooseLengths S)

theorem intermediate_recovers {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (S : Nat → Prop) (k : Nat) :
    intermediateLogic B u S (cycleSeparator u (k+2)) ↔ S k := by
  exact extension_recovers_lengths ext u _ _ (by omega : 2 ≤ k+2)

theorem intermediate_order {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (S T : Nat → Prop) :
    (∀ a, intermediateLogic B u S a → intermediateLogic B u T a) ↔ (∀ k, S k → T k) := by
  constructor
  · intro h k hk
    exact (intermediate_recovers ext u T k).mp (h _ ((intermediate_recovers ext u S k).mpr hk))
  · intro h a ha
    unfold intermediateLogic cycleLogic at *
    induction ha with
    | ax he =>
      apply Derives.ax
      rcases he with hb | ⟨m,hm,hs,he⟩
      · exact Or.inl hb
      · exact Or.inr ⟨m,hm,h _ hs,he⟩
    | mp _ _ ia ib => exact Derives.mp ia ib
    | sub σ _ ih => exact Derives.sub σ ih
    | nec _ ih => exact Derives.nec ih
    | globalNec _ ih => exact Derives.globalNec ih

theorem intermediate_interval {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (S : Nat → Prop) :
    (∀ a, valid B a → intermediateLogic B u S a) ∧
    (∀ a, intermediateLogic B u S a → fairLimit (fun _ R => valid R a)) :=
  ⟨fun _ ha => Derives.ax (Or.inl ha),fun _ ha => cycle_logic_fair ext u _ ha⟩

theorem explicit_intermediate_injection (u : Bool) {S T : Nat → Prop}
    (h : intermediateLogic bitFrame u S = intermediateLogic bitFrame u T) : S = T := by
  funext k
  apply propext
  rw [← intermediate_recovers bit_frame_extensions u S k, h,
      intermediate_recovers bit_frame_extensions u T k]

end RandomKripke
