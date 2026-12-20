import RandomKripke.ShadowObstruction

/-! Each of the five rows in the eight-point witness is indispensable.
The conclusion concerns row inclusion, independent of minimum frame order. -/
namespace RandomKripke
open ProfileRules

def triangleSubrule (code : Nat) :=
  ∀ u v : Fin 8, code.testBit (8*u.val+v.val) = true →
    Nat.testBit 0x0800008000402080 (8*u.val+v.val) = true

def triangleFacts (M H : Mask 3) :=
  ((M 0 ∧ ¬ M 1) ↔ ¬ H 1) ∧ ((M 1 ∧ ¬ M 0) ↔ ¬ H 0) ∧
  ((M 0 ∧ M 1) ↔ ¬ H 2) ∧ (H 0 ∨ H 1) ∧
  (M 2 → (M 0 ↔ M 1)) ∧ (M 0 → M 1 → M 2)

def triangleBits (M : Mask 3) (code : Nat) :=
  ((M 0 ∧ ¬ M 1) → code.testBit 13 = true) ∧
  ((M 1 ∧ ¬ M 0) → code.testBit 22 = true) ∧
  ((M 0 ∧ M 1) → code.testBit 59 = true) ∧
  ((M 2 ∧ ¬ M 1) → code.testBit 39 = true) ∧
  ((¬ M 0 ∧ ¬ M 1 ∧ ¬ M 2) → code.testBit 7 = true)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem triangle_facts {M H : Mask 3} {code : Nat} (sub : triangleSubrule code)
    (row : ruleBits code M H) : triangleFacts M H ∧ triangleBits M code := by
  have check : ∀ u v : Fin 8, Nat.testBit 0x0800008000402080 (8*u.val+v.val) = true →
      triangleFacts (fun i => u.val.testBit i.val = true) (fun i => v.val.testBit i.val = true) ∧
      triangleBits (fun i => u.val.testBit i.val = true) (2^(8*u.val+v.val)) := by
    simp only [triangleFacts,triangleBits]
    decide
  obtain ⟨u,v,p,q,h⟩ := row
  rw [funext (fun i => propext (p i)),funext (fun i => propext (q i))]
  obtain ⟨facts,bits⟩ := check u v (sub u v h)
  refine ⟨facts,?_⟩
  have tr (j) (hj : Nat.testBit (2^(8*u.val+v.val)) j = true) : code.testBit j = true := by
    simp [Nat.testBit_two_pow] at hj
    grind
  exact ⟨fun a => tr _ (bits.1 a),fun b => tr _ (bits.2.1 b),fun p => tr _ (bits.2.2.1 p),
    fun d => tr _ (bits.2.2.2.1 d),fun o => tr _ (bits.2.2.2.2 o)⟩

variable {X : Type} {R : X → X → Prop} {P : Fin 3 → X → Prop}

theorem triangle_both (z : X) (no : ¬ missedCycle R 2)
    (facts : satisfies triangleFacts R P) : ∃ x, P 0 x ∧ P 1 x := by
  apply Classical.byContradiction
  intro empty
  have dis (x) : ¬ (P 0 x ∧ P 1 x) := fun h => empty ⟨x,h⟩
  have A (x) : P 0 x ↔ ¬ reaches R (P 1) x := by
    have h : (P 0 x ∧ ¬ P 1 x) ↔ ¬ reaches R (P 1) x := (facts x).1
    exact Iff.trans ⟨fun p => ⟨p,fun q => dis x ⟨p,q⟩⟩,And.left⟩ h
  have B (x) : P 1 x ↔ ¬ reaches R (P 0) x := by
    have h : (P 1 x ∧ ¬ P 0 x) ↔ ¬ reaches R (P 0) x := (facts x).2.1
    exact Iff.trans ⟨fun q => ⟨q,fun p => dis x ⟨p,q⟩⟩,And.left⟩ h
  have c (x) : reaches R (P 2) x :=
    Classical.byContradiction fun miss => dis x ((facts x).2.2.1.mpr miss)
  obtain ⟨y,_,cy⟩ := c z
  have same : P 0 y ↔ P 1 y := (facts y).2.2.2.2.1 cy
  obtain ⟨a,_,ha⟩ : reaches R (P 0) y :=
    Classical.byContradiction fun miss => (fun q => dis y ⟨same.mpr q,q⟩) ((B y).mpr miss)
  obtain ⟨b,_,hb⟩ : reaches R (P 1) y :=
    Classical.byContradiction fun miss => (fun p => dis y ⟨p,same.mp p⟩) ((A y).mpr miss)
  apply no
  refine ⟨fun i => if i = 0 then P 0 else P 1,?_,?_,?_⟩
  · intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · exact ⟨a,ha⟩
    exact ⟨b,hb⟩
  · intro i j ne x
    have := dis x
    have h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact this
    exact fun p => this ⟨p.2,p.1⟩
  intro i x
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact A x
  exact B x

theorem triangle_mandatory {code : Nat} (sub : triangleSubrule code)
    (ext : extendsUpTo R 3) (no : ¬ missedCycle R 2) (sat : satisfies (ruleBits code) R P) :
    triangleSupport code := by
  have facts : satisfies triangleFacts R P := fun x => (triangle_facts sub (sat x)).1
  have bits (x) : triangleBits (fun i => P i x) code := (triangle_facts sub (sat x)).2
  obtain ⟨t,_,_⟩ := ext [] (by simp) (by simp) (fun _ => True) (fun _ => True) True
  obtain ⟨z,za,zb⟩ := triangle_both t no facts
  have miss : ¬ reaches R (P 2) z := (facts z).2.2.1.mp ⟨za,zb⟩
  have nc (x) (e : R z x) : ¬ P 2 x := fun c => miss ⟨x,e,c⟩
  have az : reaches R (P 0) z :=
    Classical.byContradiction fun h => ((facts z).2.1.mpr h).2 za
  have bz : reaches R (P 1) z :=
    Classical.byContradiction fun h => ((facts z).1.mpr h).2 zb
  obtain ⟨a,ea,pa⟩ := az
  obtain ⟨b,eb,pb⟩ := bz
  have na : ¬ P 1 a := fun h => nc _ ea ((facts a).2.2.2.2.2 pa h)
  have nb : ¬ P 0 b := fun h => nc _ eb ((facts b).2.2.2.2.2 h pb)
  have mx : ¬ reaches R (P 1) a := (facts a).1.mp ⟨pa,na⟩
  have my : ¬ reaches R (P 0) b := (facts b).2.1.mp ⟨pb,nb⟩
  have ca : reaches R (P 2) a :=
    Classical.byContradiction fun h => na ((facts a).2.2.1.mpr h).2
  obtain ⟨d,ed,cd⟩ := ca
  have db : ¬ P 1 d := fun h => mx ⟨_,ed,h⟩
  have nd : [a,b,z].Nodup := by simp; grind
  obtain ⟨o,_,_,all⟩ := ext [a,b,z] nd (by simp) (fun _ => True) (fun _ => True) True
  have oa : ¬ P 0 o := fun h => my ⟨o,(all b (by simp)).1.mpr trivial,h⟩
  have ob : ¬ P 1 o := fun h => mx ⟨o,(all a (by simp)).1.mpr trivial,h⟩
  have oc := nc o ((all z (by simp)).1.mpr trivial)
  have i := (bits a).1 ⟨pa,na⟩
  have j := (bits b).2.1 ⟨pb,nb⟩
  have k := (bits z).2.2.1 ⟨za,zb⟩
  have l := (bits d).2.2.2.1 ⟨cd,db⟩
  have p := (bits o).2.2.2.2 ⟨oa,ob,oc⟩
  have index : ∀ x : Fin 8, let q := 8*triangleMembership x + triangleHits x
                            q = 13 ∨ q = 22 ∨ q = 59 ∨ q = 39 ∨ q = 7 := by decide
  intro x
  rcases index x with h|h|h|h|h <;> rw [h] <;> assumption

theorem triangle_minimal (code : Nat) (sub : triangleSubrule code) :
    (¬ fairLimit (fun _ R => ¬ ∃ P, satisfies (ruleBits code) R P)) ↔ triangleSupport code := by
  constructor
  · intro recurs
    apply Classical.byContradiction
    intro bad
    apply recurs
    apply fairTypical.mono (P := fun _ R => extendsUpTo R 3 ∧ ¬ missedCycle R 2)
      (Q := fun _ R => ¬ ∃ P, satisfies (ruleBits code) R P)
      (fairTypical.meet (P := fun _ R => extendsUpTo R 3) (Q := fun _ R => ¬ missedCycle R 2)
        (fair_signed_extensions 3) (fair_missed_cycle 2 (by decide)))
    rintro _ _ ⟨ext,no⟩ ⟨P,sat⟩
    exact bad (triangle_mandatory sub ext no sat)
  intro h zero
  obtain ⟨_,_,yes,no⟩ := fairTypical.possible (P := fun _ R =>
    (∃ P, satisfies (ruleBits code) R P) ∧ ¬ ∃ P, satisfies (ruleBits code) R P)
    (fairTypical.meet (P := fun _ R => ∃ P, satisfies (ruleBits code) R P)
      (Q := fun _ R => ¬ ∃ P, satisfies (ruleBits code) R P) (triangle_support_image h).2 zero)
  exact no yes

end RandomKripke
