import RandomKripke.OddCycles

/-! The proposed normal logic and the almost sure logic validate exactly
the same finite frames. In the basic language a finite validating frame
can have several components. We work at each point separately. -/

namespace RandomKripke
open Formula

variable {u : Bool} {n m : Nat} {B : Nat → Nat → Prop}

theorem indexed_fragment {f : Fin m → Formula} (h : ∀ i, inFragment u (f i)) :
    inFragment u (allIndices f) := by
  unfold allIndices
  generalize List.finRange m = l
  induction l with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons i _ ih => exact ⟨h i,ih⟩

theorem everywhere_fragment {a : Formula} (h : inFragment u a) :
    inFragment u (everywhere u a) := by
  cases u
  · exact h
  · exact ⟨rfl,h⟩

theorem characteristic_fragment (u : Bool) (S : Fin m → Fin m → Prop) :
    inFragment u (characteristic u S) := by
  apply everywhere_fragment
  refine ⟨indexed_fragment (fun _ => everywhere_fragment True.intro),?_,?_⟩
  · refine ⟨indexed_fragment (fun _ => True.intro),indexed_fragment ?_⟩
    intro i
    apply indexed_fragment
    intro j
    split <;> exact ⟨True.intro,True.intro⟩
  · apply indexed_fragment
    intro i
    apply indexed_fragment
    intro j
    unfold edgeAt
    refine ⟨True.intro,?_⟩
    split <;> exact True.intro

/-- The paper defines the basic list by translating the universal one.
Testing almost sure validity after translation gives the same list. -/
theorem characteristic_translate (u v : Bool) {S : Fin m → Fin m → Prop}
    (hc : hasCentre S) (ha : fairFormula (characteristic u S)) :
    fairFormula (characteristic v S) := by
  have hm : 0 < m := by obtain ⟨c,_⟩ := hc; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  apply fairTypical.mono
    (P := fun _ R => twoSteps R ∧ valid R (characteristic u S))
    (Q := fun _ R => valid R (characteristic v S))
    (fairTypical.meet (P := fun _ R => twoSteps R)
      (Q := fun _ R => valid R (characteristic u S)) fair_two_steps ha)
  intro _ R h
  apply Classical.byContradiction
  intro bad
  exact (characteristic_iff u (fun _ => h.1) S hm).mpr
    ((characteristic_iff v (fun _ => h.1) S hm).mp bad) h.2

theorem translated_list (u : Bool) (a : Formula) :
    proposedExtras u a ↔ ∃ (m : Nat) (S : Fin m → Fin m → Prop), hasCentre S ∧
      fairFormula (characteristic true S) ∧ a = characteristic u S := by
  constructor
  · rintro ⟨ha,m,S,hc,rfl⟩
    exact ⟨m,S,hc,characteristic_translate u true hc ha,rfl⟩
  rintro ⟨m,S,hc,hf,rfl⟩
  exact ⟨characteristic_translate true u hc hf,m,S,hc,rfl⟩

def proposalLogic (B : Nat → Nat → Prop) (u : Bool) :=
  DerivesIn u (fun b => valid B b ∨ proposedExtras u b)

def validatesTheory {X : Type} (R : X → X → Prop) (L : Formula → Prop) :=
  ∀ a, L a → valid R a

theorem base_two_steps (ext : realizesExtensions B) : twoSteps B := by
  intro x y
  obtain ⟨z,_,_,h⟩ := ext (x+y+1) (fun _ => True) (fun _ => True) True
  exact ⟨z,(h x (by omega)).1.mpr True.intro,(h y (by omega)).2.mpr True.intro⟩

/-- In either language the relevant finite component must have a
centre. Otherwise its own diagram is already excluded by the base. -/
theorem component_consequence (ext : realizesExtensions B) (u : Bool)
    {S : Fin m → Fin m → Prop} (i : Fin m) (ht : u = false → twoSteps S)
    (h : validatesTheory S (proposalLogic B u)) {a : Formula} (ha : fairFormula a) :
    valid S a := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hc : hasCentre S := by
    apply Classical.byContradiction
    intro no
    have base : valid B (characteristic u S) := by
      apply Classical.byContradiction
      intro bad
      exact no ((extension_image_iff ext S).mp
        ((characteristic_iff u (fun _ => base_two_steps ext) S hm).mp bad))
    have hs := h _ (DerivesIn.ax (characteristic_fragment u S) (Or.inl base))
    apply (characteristic_iff u ht S hm).mpr _ hs
    refine ⟨id,fun z => ⟨z,rfl⟩,?_⟩
    intro x y
    simp
  apply finite_central_consequence u hc _ ha
  rintro b hb
  have frag : inFragment u b := by
    rcases hb with ⟨_,_,T,_,rfl⟩
    exact characteristic_fragment _ T
  exact h _ (DerivesIn.ax frag (Or.inr hb))

section Basic

variable {R : Fin n → Fin n → Prop}

/-- On every edge, the double box has the same truth value at both
ends. It also implies its argument at the current point. -/
def stableBox :=
  let p := atom 0
  let q := everywhere false p
  conj (neg (conj q (neg (conj p (boxHere q)))))
    (neg (conj (neg q) (neg (boxHere (neg q)))))

theorem stable_base (ext : realizesExtensions B) : valid B stableBox := by
  intro v x
  let q := everywhere false (atom 0)
  have atPoint (y) : holds B v q y ↔ ∀ z, v 0 z :=
    everywhere_iff _ _ _ _ (fun _ => base_two_steps ext) _
  constructor
  · rintro ⟨hx,hn⟩
    have all := (atPoint x).mp hx
    exact hn ⟨all x,(box_here_iff _ _ _ _).mpr (fun y _ => (atPoint y).mpr all)⟩
  · rintro ⟨hx,hn⟩
    exact hn ((box_here_iff _ _ _ _).mpr
      (fun y _ hy => hx ((atPoint x).mpr ((atPoint y).mp hy))))

def cone (R : Fin n → Fin n → Prop) (x y : Fin n) := ∃ z, R x z ∧ R z y

theorem cone_box (R : Fin n → Fin n → Prop) (P : Fin n → Prop) (x : Fin n) :
    holds R (fun _ => P) (everywhere false (atom 0)) x ↔ ∀ y, cone R x y → P y := by
  simp only [everywhere,Bool.false_eq_true,ite_false,box_here_iff,holds,cone]
  constructor
  · rintro h y ⟨z,e,f⟩
    exact h z e y f
  exact fun h z e y f => h y ⟨z,e,f⟩

theorem cone_structure (h : valid R stableBox) :
    (∀ x, cone R x x) ∧ (∀ x y, R x y → ∀ z, cone R x z ↔ cone R y z) := by
  have self (x) := (cone_box R (cone R x) x).mpr (fun _ h => h)
  constructor
  · intro x
    apply Classical.byContradiction
    intro hn
    exact (h (fun _ => cone R x) x).1 ⟨self x,fun he => hn he.1⟩
  intro x y e z
  constructor
  · intro hz
    apply Classical.byContradiction
    intro hn
    have no := fun hp => hn ((cone_box R (cone R y) x).mp hp z hz)
    exact (h (fun _ => cone R y) x).2 ⟨no,fun hb =>
      (box_here_iff _ _ _ _).mp hb y e (self y)⟩
  · intro hz
    apply Classical.byContradiction
    intro hn
    exact (h (fun _ => cone R x) x).1 ⟨self x,fun hb =>
      hn ((cone_box R (cone R x) y).mp ((box_here_iff _ _ _ _).mp hb.2 y e) z hz)⟩

/-- Enumerate a finite set without repetitions. -/
theorem enumerate_set (P : Fin n → Prop) :
    ∃ (m : Nat) (e : Fin m → Fin n), (∀ i j, e i = e j → i = j) ∧
      ∀ y, P y ↔ ∃ i, e i = y := by
  classical
  let l := (List.finRange n).filter (fun y => decide (P y))
  have nd : l.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have ne := List.pairwise_iff_getElem.mp nd
  refine ⟨l.length,l.get,?_,?_⟩
  · intro i j eq
    rw [List.get_eq_getElem,List.get_eq_getElem] at eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | he | gt
    · exact False.elim (ne _ _ i.isLt j.isLt lt eq)
    · exact he
    exact False.elim (ne _ _ j.isLt i.isLt gt eq.symm)
  intro y
  have mem : y ∈ l ↔ P y := by simp [l,List.mem_finRange]
  rw [← mem]
  constructor
  · exact List.get_of_mem
  rintro ⟨i,rfl⟩
  exact List.get_mem l i

/-- Basic formulas are insensitive to everything outside a successor-closed set. -/
theorem restrict_basic {e : Fin m → Fin n}
    (closed : ∀ i y, R (e i) y → ∃ j, e j = y)
    (V : Nat → Fin n → Prop) (W : Nat → Fin m → Prop)
    (matchVal : ∀ k i, V k (e i) ↔ W k i) {a : Formula} (ha : inFragment false a)
    (i : Fin m) :
    holds R V a (e i) ↔ holds (fun j k => R (e j) (e k)) W a i := by
  induction a generalizing i with
  | atom k => exact matchVal k i
  | neg a ih => exact not_congr (ih ha i)
  | conj a b ih jh => exact and_congr (ih ha.1 i) (jh ha.2 i)
  | dia a ih =>
    constructor
    · rintro ⟨y,edge,h⟩
      obtain ⟨j,rfl⟩ := closed i y edge
      exact ⟨j,edge,(ih ha j).mp h⟩
    · rintro ⟨j,edge,h⟩
      exact ⟨e j,edge,(ih ha j).mpr h⟩
  | globalBox a => exact False.elim (Bool.false_ne_true ha.1)

theorem basic_finite_consequence (ext : realizesExtensions B)
    (h : validatesTheory R (proposalLogic B false))
    {a : Formula} (frag : inFragment false a) (ha : fairFormula a) : valid R a := by
  have hs := h stableBox (DerivesIn.ax (by simp [stableBox,boxHere,everywhere,inFragment])
    (Or.inl (stable_base ext)))
  obtain ⟨self,step⟩ := cone_structure hs
  intro V x
  obtain ⟨m,e,inj,range⟩ := enumerate_set (cone R x)
  obtain ⟨i,hi⟩ := (range x).mp (self x)
  have same (j : Fin m) (y) : cone R x y ↔ cone R (e j) y := by
    obtain ⟨z,hz,hj⟩ := (range _).mpr ⟨j,rfl⟩
    exact (step x z hz y).trans (step z _ hj y)
  have closed (j y) (edge : R (e j) y) : ∃ k, e k = y :=
    (range _).mp ((same j _).mpr ((step _ _ edge y).mpr (self y)))
  let S := fun j k => R (e j) (e k)
  have ht : twoSteps S := by
    intro j k
    obtain ⟨z,hz,hk⟩ := (same j _).mp ((range _).mpr ⟨k,rfl⟩)
    obtain ⟨l,rfl⟩ := closed j z hz
    exact ⟨l,hz,hk⟩
  have sub : validatesTheory S (proposalLogic B false) := by
    intro b hb W j
    let U := fun p y => ∃ k, e k = y ∧ W p k
    have agree (p k) : U p (e k) ↔ W p k := by
      constructor
      · rintro ⟨l,eq,hl⟩
        exact inj l k eq ▸ hl
      exact fun hh => ⟨k,rfl,hh⟩
    exact (restrict_basic closed U W agree (proof_in_fragment hb) j).mp (h b hb U _)
  have result := component_consequence ext false i (fun _ => ht) sub ha
  rw [← hi]
  exact (restrict_basic closed V (fun p j => V p (e j)) (fun _ _ => Iff.rfl) frag i).mpr
    (result _ i)

end Basic

theorem proposal_sound (ext : realizesExtensions B) {a : Formula}
    (ha : proposalLogic B u a) : inFragment u a ∧ fairFormula a := by
  refine ⟨proof_in_fragment ha,typical_derivation fairTypical ?_ (forget_fragment ha)⟩
  rintro b (hb | he)
  · exact fair_base_validity ext hb
  exact he.1

/-- A finite frame validates the proposed logic exactly when it
validates every almost sure formula in the chosen language. -/
theorem proposal_finite_frames (ext : realizesExtensions B) (u : Bool)
    (R : Fin n → Fin n → Prop) :
    validatesTheory R (proposalLogic B u) ↔
      validatesTheory R (fun a => inFragment u a ∧ fairFormula a) := by
  constructor
  · intro h a ha
    cases u with
    | false => exact basic_finite_consequence ext h ha.1 ha.2
    | true => exact fun V x => component_consequence ext true x (by simp) h ha.2 V x
  · exact fun h a ha => h a (proposal_sound ext ha)

/-- Finite Kripke frame property, with the language restriction explicit. -/
def finiteFrameProperty (u : Bool) (L : Formula → Prop) :=
  ∀ a, inFragment u a → ¬ L a →
    ∃ (m : Nat) (S : Fin m → Fin m → Prop), validatesTheory S L ∧ ¬ valid S a

/-- The obstruction applies to every extension still omitting even
one almost sure formula in the chosen language. -/
theorem extension_no_fmp (ext : realizesExtensions B) (u : Bool)
    (L : Formula → Prop) (includes : ∀ b, proposalLogic B u b → L b)
    {a : Formula} (frag : inFragment u a) (ha : fairFormula a) (missing : ¬ L a) :
    ¬ finiteFrameProperty u L := by
  intro prop
  obtain ⟨m,S,h,bad⟩ := prop a frag missing
  have hS : validatesTheory S (proposalLogic B u) := fun b hb => h b (includes b hb)
  exact bad ((proposal_finite_frames ext u S).mp hS a ⟨frag,ha⟩)

theorem proposal_no_fmp (ext : realizesExtensions B) (u : Bool) :
    ¬ finiteFrameProperty u (proposalLogic B u) := by
  obtain ⟨hl,hf,hn⟩ := finite_cycle_counterexample ext u
  exact extension_no_fmp ext u _ (fun _ h => h) (one_letter_in_fragment hl) hf
    (fun hp => hn (forget_fragment hp))

def boundedLogic (B : Nat → Nat → Prop) (u : Bool) :=
  DerivesIn u (fun b => valid B b ∨ boundedExtras b)

theorem proposal_in_bounded {a : Formula} (h : proposalLogic B u a) :
    boundedLogic B u a :=
  extend_proof (fun _ hb hp => DerivesIn.ax hb (Or.imp_right proposal_bounded hp)) h

theorem bounded_no_fmp (ext : realizesExtensions B) (u : Bool) :
    ¬ finiteFrameProperty u (boundedLogic B u) :=
  extension_no_fmp ext u _ (fun _ => proposal_in_bounded)
    (one_letter_in_fragment (fork_one_letter u)) (fork_almost_sure u)
    (fun hp => bounded_finite_gap ext u (forget_fragment hp))

theorem bounded_wheel_list (ext : realizesExtensions B) (u : Bool) (Γ : List Formula)
    (h : ∀ a ∈ Γ, boundedLogic B u a) :
    ∃ d, ∀ M, d ≤ M → (∀ a, valid B a ∨ a ∈ Γ → valid (testWheel M) a) ∧
      ¬ valid (testWheel M) (forkFormula u) :=
  eventual_wheel_list ext u Γ (fun a ha =>
    wheel_proof (fun _ => wheel_eventually ext) (forget_fragment (h a ha)))

/-- Noncompactness of finite frame consequence at one fixed formula.
Even each finite list of derived theorems has a finite centred
counterframe, whereas the whole theory has none, centred or otherwise. -/
theorem proposal_noncompact (ext : realizesExtensions B) (u : Bool) :
    (∀ n (R : Fin n → Fin n → Prop), validatesTheory R (proposalLogic B u) →
      valid R (forkFormula u)) ∧
    (∀ Γ : List Formula, (∀ a ∈ Γ, proposalLogic B u a) →
      ∃ (m : Nat) (S : Fin m → Fin m → Prop), hasCentre S ∧
        (∀ a, valid B a ∨ a ∈ Γ → valid S a) ∧ ¬ valid S (forkFormula u)) := by
  refine ⟨fun _ R h => (proposal_finite_frames ext u R).mp h _
    ⟨one_letter_in_fragment (fork_one_letter u),fork_almost_sure u⟩,?_⟩
  intro Γ h
  obtain ⟨d,hd⟩ := bounded_wheel_list ext u Γ (fun a ha => proposal_in_bounded (h a ha))
  exact ⟨_,testWheel d,wheel_centre _,hd d (Nat.le_refl _)⟩

/-- A literal version with the universal list tested before translation. -/
theorem translated_proposal_gap (ext : realizesExtensions B) (u : Bool) :
    usesOnlyZero u (forkFormula u) ∧ fairFormula (forkFormula u) ∧
    ¬ DerivesIn u (fun b => valid B b ∨ ∃ (m : Nat) (S : Fin m → Fin m → Prop),
      hasCentre S ∧ fairFormula (characteristic true S) ∧ b = characteristic u S)
        (forkFormula u) := by
  obtain ⟨hl,hf,hn⟩ := finite_cycle_counterexample ext u
  refine ⟨hl,hf,fun h => hn (forget_fragment (u := u) ?_)⟩
  exact extend_proof (fun b hb hax =>
    DerivesIn.ax hb (Or.imp_right (translated_list u b).mpr hax)) h

end RandomKripke
