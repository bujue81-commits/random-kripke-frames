import Std

/-! Semantic part of the missing-cycle separation argument.
The language uses negation and diamond, so box is a derived operator.
No probability assumptions enter the proof. -/

namespace RandomKripke

section GapTransfer

inductive Formula where
  | atom : Nat → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | dia : Formula → Formula
  | globalBox : Formula → Formula

def cost : Formula → Nat
  | .atom _ => 0
  | .neg a | .globalBox a => cost a
  | .conj a b => cost a + cost b
  | .dia a => cost a + 1

variable {W : Type} (R : W → W → Prop) (V : Nat → W → Prop)

def holds : Formula → W → Prop
  | .atom n, x => V n x
  | .neg a, x => ¬ holds a x
  | .conj a b, x => holds a x ∧ holds b x
  | .dia a, x => ∃ y, R x y ∧ holds a y
  | .globalBox a, _ => ∀ y, holds a y

def valid (a : Formula) := ∀ v : Nat → W → Prop, ∀ x, holds R v a x

def fill (i x y : W) := R x y ∨ y = i

/-- Each row misses at most one point. -/
def sparseGaps := ∀ x i y, ¬ R x i → y ≠ i → R x y

/-- At a fixed valuation, one exceptional column per diamond occurrence suffices.
For a satisfiable operand mark any one witness, even if there are several. -/
theorem exceptions (hs : sparseGaps R) (a : Formula) :
    ∃ bad : List W, bad.length ≤ cost a ∧
      ∀ i, i ∉ bad → ∀ x, holds (fill R i) V a x ↔ holds R V a x := by
  induction a with
  | atom n => exact ⟨[], Nat.le_refl 0, fun _ _ _ => Iff.rfl⟩
  | neg a ih =>
    obtain ⟨l, hl, h⟩ := ih
    exact ⟨l, hl, fun i hi x => not_congr (h i hi x)⟩
  | conj a b ha hb =>
    obtain ⟨l, hl, f⟩ := ha
    obtain ⟨k, hk, g⟩ := hb
    refine ⟨l ++ k, ?_, ?_⟩
    · rw [List.length_append, cost]
      exact Nat.add_le_add hl hk
    · intro i hi x
      simp only [List.mem_append, not_or] at hi
      exact and_congr (f i hi.1 x) (g i hi.2 x)
  | globalBox a ih =>
    obtain ⟨l, hl, h⟩ := ih
    exact ⟨l, hl, fun i hi _ => forall_congr' (h i hi)⟩
  | dia a ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases hw : ∃ z, holds R V a z
    · obtain ⟨z, hz⟩ := hw
      refine ⟨z :: l, Nat.succ_le_succ hl, ?_⟩
      intro i hi x
      simp only [List.mem_cons, not_or] at hi
      constructor
      · rintro ⟨y, hy, ha⟩
        by_cases hx : R x i
        · have hxy : R x y := by
            rcases hy with hr | rfl
            · exact hr
            · exact hx
          exact ⟨y, hxy, (h i hi.2 y).mp ha⟩
        · exact ⟨z, hs x i z hx (Ne.symm hi.1), hz⟩
      · rintro ⟨y, hy, ha⟩
        exact ⟨y, Or.inl hy, (h i hi.2 y).mpr ha⟩
    · refine ⟨l, Nat.le.step hl, ?_⟩
      intro i hi x
      constructor
      · rintro ⟨y, _, ha⟩
        exact False.elim (hw ⟨y, (h i hi y).mp ha⟩)
      · rintro ⟨y, hy, ha⟩
        exact ⟨y, Or.inl hy, (h i hi y).mpr ha⟩

/-- If every one-column repair in a long enough list validates a formula,
then the original frame validates that formula, at every valuation. -/
theorem transfer (hs : sparseGaps R) (cols : List W) (hd : cols.Nodup)
    (a : Formula) (hc : cost a < cols.length)
    (hp : ∀ i ∈ cols, valid (fill R i) a) : valid R a := by
  intro v x
  obtain ⟨bad, hb, h⟩ := exceptions R v hs a
  by_cases hall : cols ⊆ bad
  · exact False.elim ((Nat.not_le_of_gt hc) (Nat.le_trans (hd.length_le_of_subset hall) hb))
  · have hex : ∃ i ∈ cols, i ∉ bad := by
      apply Classical.byContradiction
      intro hn
      apply hall
      intro i hi
      exact Classical.byContradiction (fun hbad => hn ⟨i, hi, hbad⟩)
    obtain ⟨i, hi, hbad⟩ := hex
    exact (h i hbad x).mp (hp i hi v x)

end GapTransfer

section CycleSeparation

/-- The centre is none, the peripheral points are some i. -/
def cycle (m : Nat) : Option (Fin m) → Option (Fin m) → Prop
  | none, _ => True
  | some i, y => y ≠ some ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt
      (Nat.zero_le i.val) i.isLt)⟩

theorem cycle_sparse (m : Nat) : sparseGaps (cycle m) := by
  intro x i y hi hy
  cases x with
  | none => exact True.intro
  | some j =>
    simp only [cycle, ne_eq, Classical.not_not] at hi
    subst i
    exact hy

theorem cycle_transfer (m : Nat) (a : Formula) (hc : cost a < m)
    (hp : ∀ i : Fin m, valid (fill (cycle m) (some i)) a) : valid (cycle m) a := by
  apply transfer (cycle m) (cycle_sparse m) ((List.finRange m).map some) _ a
  · simpa using hc
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hp i
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Option.some.inj e)) (List.nodup_finRange m)

def budget : List Formula → Nat
  | [] => 0
  | a :: rest => cost a + budget rest

theorem within (Γ : List Formula) (a : Formula) (ha : a ∈ Γ) : cost a ≤ budget Γ := by
  induction Γ with
  | nil => simp at ha
  | cons b rest ih =>
    rw [budget]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- Conditional semantic separation for arbitrary base and target logics.
The three hypotheses are respectively the base-frame fact, the path fact
and the existence of a separating formula for each cycle. -/
theorem separate (base target : Formula → Prop)
    (hb : ∀ m, 2 ≤ m → ∀ a, base a → valid (cycle m) a)
    (hp : ∀ m, 2 ≤ m → ∀ a, target a →
        ∀ i : Fin m, valid (fill (cycle m) (some i)) a)
    (hz : ∀ m, 2 ≤ m → ∃ a, target a ∧ ¬ valid (cycle m) a)
    (Γ : List Formula) (hs : ∀ a ∈ Γ, target a) :
    ∃ m, 2 ≤ m ∧ (∀ a, base a ∨ a ∈ Γ → valid (cycle m) a) ∧
      ∃ a, target a ∧ ¬ valid (cycle m) a := by
  let m := budget Γ + 2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  refine ⟨m, hm, ?_, hz m hm⟩
  intro a ha
  rcases ha with h | h
  · exact hb m hm a h
  · apply cycle_transfer m a _ (hp m hm a (hs a h))
    have := within Γ a h
    unfold m
    omega

end CycleSeparation

section NormalRules

/-- The defining successor-image equality for an onto bounded morphism. -/
def mapsOnto {X Y : Type} (S : X → X → Prop) (T : Y → Y → Prop) (f : X → Y) :=
  (∀ z, ∃ x, f x = z) ∧ (∀ x z, T (f x) z ↔ ∃ y, S x y ∧ f y = z)

theorem pullback {X Y : Type} {S : X → X → Prop} {T : Y → Y → Prop} {f : X → Y}
    (hf : mapsOnto S T f) (v : Nat → Y → Prop) (a : Formula) (x : X) :
    holds S (fun n y => v n (f y)) a x ↔ holds T v a (f x) := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg a ih => exact not_congr (ih x)
  | conj a b ia ib => exact and_congr (ia x) (ib x)
  | dia a ih =>
    constructor
    · rintro ⟨y, hy, ha⟩
      exact ⟨f y, (hf.2 x _).mpr ⟨y, hy, rfl⟩, (ih y).mp ha⟩
    · rintro ⟨z, hz, ha⟩
      obtain ⟨y, hy, rfl⟩ := (hf.2 x z).mp hz
      exact ⟨y, hy, (ih y).mpr ha⟩
  | globalBox a ih =>
    simp only [holds]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := hf.1 z
      exact (ih y).mp (h y)
    · exact fun h y => (ih y).mpr (h (f y))

theorem image_valid {X Y : Type} {S : X → X → Prop} {T : Y → Y → Prop} {f : X → Y}
    (hf : mapsOnto S T f) {a : Formula} (h : valid S a) : valid T a := by
  intro v z
  obtain ⟨x, rfl⟩ := hf.1 z
  exact (pullback hf v a x).mp (h _ x)

def substitute (σ : Nat → Formula) : Formula → Formula
  | .atom n => σ n
  | .neg a => .neg (substitute σ a)
  | .conj a b => .conj (substitute σ a) (substitute σ b)
  | .dia a => .dia (substitute σ a)
  | .globalBox a => .globalBox (substitute σ a)

theorem substitution {X : Type} (S : X → X → Prop) (v : Nat → X → Prop)
    (σ : Nat → Formula) (a : Formula) (x : X) :
    holds S v (substitute σ a) x ↔ holds S (fun n => holds S v (σ n)) a x := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg a ih => exact not_congr (ih x)
  | conj a b ia ib => exact and_congr (ia x) (ib x)
  | dia a ih => exact exists_congr (fun y => and_congr Iff.rfl (ih y))
  | globalBox a ih => exact forall_congr' ih

/-- Normal closure, with implication and local box as abbreviations. -/
inductive Derives (axioms : Formula → Prop) : Formula → Prop where
  | ax {a} : axioms a → Derives axioms a
  | mp {a b} : Derives axioms a → Derives axioms (.neg (.conj a (.neg b))) →
      Derives axioms b
  | sub {a} (σ) : Derives axioms a → Derives axioms (substitute σ a)
  | nec {a} : Derives axioms a → Derives axioms (.neg (.dia (.neg a)))
  | globalNec {a} : Derives axioms a → Derives axioms (.globalBox a)

theorem sound {X : Type} {S : X → X → Prop} {axioms : Formula → Prop}
    (h : ∀ a, axioms a → valid S a) {a} (ha : Derives axioms a) : valid S a := by
  induction ha with
  | ax hax => exact h _ hax
  | mp _ _ ia ib =>
    intro v x
    exact Classical.byContradiction (fun hn => ib v x ⟨ia v x, hn⟩)
  | sub σ _ ih =>
    intro v x
    exact (substitution S v σ _ x).mpr (ih _ x)
  | nec _ ih =>
    intro v x
    rintro ⟨y, _, hn⟩
    exact hn (ih v y)
  | globalNec _ ih => exact fun v _ => ih v

theorem not_generated (base target : Formula → Prop)
    (hb : ∀ m, 2 ≤ m → ∀ a, base a → valid (cycle m) a)
    (hp : ∀ m, 2 ≤ m → ∀ a, target a →
        ∀ i : Fin m, valid (fill (cycle m) (some i)) a)
    (hz : ∀ m, 2 ≤ m → ∃ a, target a ∧ ¬ valid (cycle m) a)
    (Γ : List Formula) (hs : ∀ a ∈ Γ, target a) :
    ∃ a, target a ∧ ¬ Derives (fun b => base b ∨ b ∈ Γ) a := by
  obtain ⟨_, _, h, a, ha, hn⟩ := separate base target hb hp hz Γ hs
  exact ⟨a, ha, fun d => hn (sound h d)⟩

end NormalRules

end RandomKripke
