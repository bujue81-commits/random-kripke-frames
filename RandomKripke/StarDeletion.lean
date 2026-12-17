import RandomKripke.RectangleCover

/-! A basic formula can lose an entire row witness away from its root.
The incidence hypotheses are finite and deterministic. No stochastic
hypothesis enters the transfer argument. -/

namespace RandomKripke
open Formula

def localOnly : Formula → Prop
  | atom _ => True
  | neg a | dia a => localOnly a
  | conj a b => localOnly a ∧ localOnly b
  | globalBox _ => False

section Deletion
variable {X : Type} {d : Nat} (R : X → X → Prop)

def hitsSet (x : X) (A : X → Prop) := ∃ y, R x y ∧ A y

/-- Keep the domain, remove incoming edges to h, then complete at c.
Only the new centre can see h. Its old witnesses will all be retained. -/
def bypass (h c x y : X) := (R x y ∧ y ≠ h) ∨ x = c ∨ y = c

structure SafeBypass (A : Fin d → X → Prop) (h c : X) : Prop where
  retain : ∀ i x, x ≠ h → hitsSet R x (A i) → ∃ y, R x y ∧ y ≠ h ∧ A i y
  sees : ∀ i, hitsSet R c (A i)
  safe : ∀ i, A i c → ∀ x, x ≠ h → hitsSet R x (A i)

theorem bypass_preserves (V : Nat → X → Prop) {h c : X} {T : Fin d → Formula}
    (hc : c ≠ h) (safe : SafeBypass R (fun i => holds R V (T i)) h c)
    (a : Formula) (ht : testsIn T a) (hb : localOnly a) :
    ∀ x, x ≠ h → (holds (bypass R h c) V a x ↔ holds R V a x) := by
  induction a with
  | atom i => exact fun _ _ => Iff.rfl
  | globalBox a _ => exact False.elim hb
  | neg a ih => exact fun x hx => not_congr (ih ht hb x hx)
  | conj a b ia ib =>
    exact fun x hx => and_congr (ia ht.1 hb.1 x hx) (ib ht.2 hb.2 x hx)
  | dia a ih =>
    obtain ⟨⟨i,rfl⟩,hti⟩ := ht
    intro x hx
    constructor
    · rintro ⟨y,(⟨he,hy⟩ | rfl | rfl),hval⟩
      · exact ⟨y,he,(ih hti hb y hy).mp hval⟩
      · exact safe.sees i
      · exact safe.safe i ((ih hti hb y hc).mp hval) x hx
    · intro hit
      obtain ⟨y,he,hy,hval⟩ := safe.retain i x hx hit
      exact ⟨y,Or.inl ⟨he,hy⟩,(ih hti hb y hy).mpr hval⟩

/-- A true bit denotes a row (the anchor has an edge to the candidate).
A false bit denotes a column (the candidate has an edge to the anchor). -/
def requiredEdge (row : Bool) (v z : X) := if row then R v z else R z v

variable (row : Fin d → Bool) (v : Fin d → X)

def privatePoint (i : Fin d) (z : X) :=
  (∀ l, z ≠ v l) ∧ ∀ l, l ≠ i → requiredEdge R (row l) (v l) z

structure PrivateSupply : Prop where
  existsPoint : ∀ i, ∃ z, privatePoint R row v i z
  successors : ∀ i, row i = true → ∀ x, x ≠ v i →
    ∃ z, R x z ∧ privatePoint R row v i z

structure StarCover (A : Fin d → X → Prop) : Prop where
  covers : ∀ z, ∃ i, blockedAt R (A i) z
  rows : ∀ i, row i = true → ∀ x, (¬ hitsSet R x (A i)) ↔ x = v i
  columns : ∀ i, row i = false → ∀ x, A i x ↔ x = v i

theorem private_block {A : Fin d → X → Prop} (cover : StarCover R row v A)
    {i l : Fin d} {z : X} (hz : privatePoint R row v i z)
    (hl : blockedAt R (A l) z) : l = i := by
  apply Classical.byContradiction
  intro ne
  have he := hz.2 l ne
  cases e : row l with
  | false =>
    rw [requiredEdge,e] at he
    rcases hl.2 with h | h
    · exact hz.1 l ((cover.columns l e z).mp h)
    · exact h ⟨v l,he,(cover.columns l e _).mpr rfl⟩
  | true =>
    rw [requiredEdge,e] at he
    rcases hl.2 with h | h
    · exact (cover.rows l e _).mpr rfl ⟨z,he,h⟩
    · exact hz.1 l ((cover.rows l e z).mp h)

theorem private_in_operand {A : Fin d → X → Prop} (cover : StarCover R row v A)
    {i : Fin d} {z : X} (hr : row i = true) (hz : privatePoint R row v i z) : A i z := by
  obtain ⟨l,hl⟩ := cover.covers z
  obtain rfl := private_block R row v cover hz hl
  exact hl.2.resolve_right (fun h => hz.1 _ ((cover.rows _ hr _).mp h))

theorem unpaired_bypass {A : Fin d → X → Prop} (cover : StarCover R row v A)
    (supply : PrivateSupply R row v) {j : Fin d} (hr : row j = true)
    (unpaired : ∀ i, row i = false → v i ≠ v j) :
    ∃ c, c ≠ v j ∧ SafeBypass R A (v j) c := by
  obtain ⟨c,hc⟩ := supply.existsPoint j
  refine ⟨c,hc.1 _,?_,?_,?_⟩
  · intro i x _ hit
    cases e : row i with
    | false =>
      obtain ⟨y,he,hy⟩ := hit
      exact ⟨y,he,((cover.columns i e _).mp hy).symm ▸ unpaired i e,hy⟩
    | true =>
      have ne : x ≠ v i := fun h => (cover.rows i e x).mpr h hit
      obtain ⟨z,he,hz⟩ := supply.successors i e x ne
      exact ⟨z,he,hz.1 _,private_in_operand R row v cover e hz⟩
  · intro i
    cases e : row i with
    | false =>
      have ne : i ≠ j := by intro h; subst i; simp [hr] at e
      have he := hc.2 i ne
      rw [requiredEdge,e] at he
      exact ⟨v i,he,(cover.columns i e _).mpr rfl⟩
    | true =>
      apply Classical.byContradiction
      exact fun hm => hc.1 i ((cover.rows i e c).mp hm)
  · intro i hi x hx
    apply Classical.byContradiction
    intro hm
    have he := private_block R row v cover hc (l := i)
      ⟨⟨⟨c,hi⟩,⟨x,hm⟩⟩,Or.inl hi⟩
    subst i
    exact hx ((cover.rows j hr x).mp hm)

end Deletion

theorem unpaired_row_is_root {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {n d : Nat} {R : Fin n → Fin n → Prop} {row : Fin d → Bool} {v : Fin d → Fin n}
    {V : Nat → Fin n → Prop} {T : Fin d → Formula} {a : Formula} {x : Fin n}
    (ht : testsIn T a) (hb : localOnly a) (hv : valid B a) (hx : ¬ holds R V a x)
    (cover : StarCover R row v (fun i => holds R V (T i)))
    (supply : PrivateSupply R row v) {j : Fin d} (hr : row j = true)
    (unpaired : ∀ i, row i = false → v i ≠ v j) : x = v j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,hc,safe⟩ := unpaired_bypass R row v cover supply hr unpaired
  have cent : hasCentre (bypass R (v j) c) :=
    ⟨c,fun _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨f,hf⟩ := (extension_image_iff ext _).mpr cent
  exact hx ((bypass_preserves R V hc safe a ht hb x ne).mp (image_valid hf hv V x))

end RandomKripke
