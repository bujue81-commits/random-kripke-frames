import RandomKripke.CapacityEquivalence

/-! Local constraints suffice without any marked vertex. -/

namespace RandomKripke
open Formula

def someRows (l : List Nat) : LabelledEvent :=
  fun n R => ∀ V, Nonempty (Fin n) →
    ∃ (k : Nat) (S : Fin k → Fin k → Prop) (W : Nat → Fin k → Prop),
      0 < k ∧ positiveImage S ∧
      ∀ z, ∃ t, observeSame (rowBits l) R V t S W z

def realisesRule {X : Type} (R : X → X → Prop) (g : Formula) :=
  Nonempty X ∧ ∃ V, ∀ x, holds R V g x

def localRuleProperty :=
  ∀ g, gateMatrix g → ¬ fairLimit (fun _ R => ¬ realisesRule R g) →
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ realisesRule D g

def forbidRule (g : Formula) := neg (everywhere false g)

theorem some_of_full_rows (full : rowProperty true) (l : List Nat) :
    fairLimit (someRows l) := by
  refine fairTypical.mono (P := imageRows true (rowBits l)) (Q := someRows l) (full l) ?_
  rintro n G h A ⟨x⟩
  obtain ⟨k,D,U,pos,⟨z,_⟩,back,_⟩ := h A x
  exact ⟨k,D,U,Nat.zero_lt_of_lt z.isLt,pos,back⟩

theorem local_rules_of_some_rows (sub : ∀ l, fairLimit (someRows l)) :
    localRuleProperty := by
  intro g mat bad
  apply Classical.byContradiction
  intro no
  apply bad
  refine fairTypical.mono (P := someRows (matrixLetters g))
    (Q := fun _ G => ¬ realisesRule G g) (sub _) ?_
  rintro n G h ⟨ne,V,all⟩
  obtain ⟨k,D,U,lt,pos,back⟩ := h V ne
  refine no ⟨k,D,pos,⟨⟨0,lt⟩⟩,U,?_⟩
  intro z
  obtain ⟨t,same⟩ := back z
  exact (matrix_agreement same mat (fun _ e => e)).mp (all t)

/-- Every point hits a relay. Each relay hits a marked point, where i is false. -/
def relayRule (g : Formula) (i m : Nat) :=
  conj g (conj (dia (atom (m+1))) (conj
    (neg (conj (atom (m+1)) (neg (dia (atom m)))))
    (neg (conj (atom m) (atom i)))))

theorem relay_shape {g : Formula} (mat : gateMatrix g) (i m : Nat) :
    gateMatrix (relayRule g i m) ∧ localDepth (forbidRule (relayRule g i m)) = 3 := by
  have le := (matrix_bound mat).2.1
  simp [gateMatrix,mat,relayRule,localDepth,forbidRule,everywhere,boxHere]
  omega

variable {X : Type} {R : X → X → Prop}

theorem relay_encode {g : Formula} (mat : gateMatrix g) {i m : Nat}
    (fresh : i + (matrixLetters g).sum < m) (step : twoSteps R)
    {V : Nat → X → Prop} {x : X} (all : ∀ y, holds R V g y) (bad : ¬ V i x) :
    realisesRule R (relayRule g i m) := by
  let W := fun (j : Nat) y => if j = m then y = x else if j = m+1 then R y x else V j y
  have old (j) (h : j < m) : W j = V j := by
    funext y
    simp [W, Nat.ne_of_lt h, show j ≠ m+1 by omega]
  have same (y) : observeSame (rowBits (matrixLetters g)) R V y R W y := by
    suffices ∀ l : List Nat, l.sum < m → observeSame (rowBits l) R V y R W y by
      exact this _ (by omega)
    intro l
    induction l with
    | nil => simp [observeSame,rowBits]
    | cons j l ih =>
      intro h a ha
      rw [List.sum_cons] at h
      simp only [rowBits,List.mem_cons] at ha
      rcases ha with rfl | rfl | e
      · simp [holds,old j (by omega)]
      · simp [holds,old j (by omega)]
      exact ih (by omega) _ e
  refine ⟨⟨x⟩,W,fun y => ⟨(matrix_agreement (same y) mat (fun _ e => e)).mp (all y),?_⟩⟩
  obtain ⟨z,yz,zx⟩ := step y x
  refine ⟨⟨z,yz,?_⟩,?_,?_⟩
  · change W (m+1) z
    simpa [W] using zx
  · rintro ⟨rel,no⟩
    refine no ⟨x,?_,?_⟩
    · change W (m+1) y at rel
      simpa [W] using rel
    · change W m x
      simp [W]
  rintro ⟨mark,yes⟩
  change W m y at mark
  have e : y = x := by simpa [W] using mark
  change W i y at yes
  rw [old i (by omega),e] at yes
  exact bad yes

theorem relay_decode {g : Formula} {i m : Nat} (step : twoSteps R)
    (rule : realisesRule R (relayRule g i m)) : ¬ valid R (matrixTest g i) := by
  obtain ⟨⟨x⟩,V,all⟩ := rule
  obtain ⟨y,_,rel⟩ := (all x).2.1
  have hit : holds R V (dia (atom m)) y :=
    Classical.byContradiction (fun no => (all y).2.2.1 ⟨rel,no⟩)
  obtain ⟨z,_,mark⟩ := hit
  intro ok
  exact ok V z ⟨(everywhere_iff R V z false (fun _ => step) g).mpr (fun t => (all t).1),
    fun yes => (all z).2.2.2 ⟨mark,yes⟩⟩

theorem matrix_of_local_rules (p : localRuleProperty) : matrixProperty := by
  intro g i mat bad
  let m := i + (matrixLetters g).sum + 1
  have recurrent : ¬ fairLimit (fun _ R => ¬ realisesRule R (relayRule g i m)) := by
    intro h
    apply bad
    refine fairTypical.mono
      (P := fun _ R => twoSteps R ∧ ¬ realisesRule R (relayRule g i m))
      (Q := fun _ R => valid R (matrixTest g i))
      (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun _ R => ¬ realisesRule R (relayRule g i m)) fair_two_steps h) ?_
    intro n R ok V x e
    exact ok.2 (relay_encode mat (Nat.lt_succ_self _) ok.1
      ((everywhere_iff R V x false (fun _ => ok.1) g).mp e.1) e.2)
  obtain ⟨k,D,pos,rule⟩ := p _ (relay_shape mat i m).1 recurrent
  have step : twoSteps D := centre_two_steps
    (Classical.byContradiction fun c => pos (fair_noncentral_zero D c))
  obtain ⟨z⟩ := rule.1
  have sat := (positive_image_iff D (Nat.zero_lt_of_lt z.isLt)).mp pos
  exact ⟨k,D,fun a ha => sat a ha.2,relay_decode step rule⟩

theorem fmp_iff_some_rows (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ l, fairLimit (someRows l) :=
  ⟨fun h => some_of_full_rows ((fmp_iff_row_property u true).mp h),
    fun h => (fmp_iff_matrix u).mpr (matrix_of_local_rules (local_rules_of_some_rows h))⟩

theorem fmp_iff_local_rules (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ localRuleProperty :=
  ⟨fun h => local_rules_of_some_rows ((fmp_iff_some_rows u).mp h),
    fun h => (fmp_iff_matrix u).mpr (matrix_of_local_rules h)⟩

theorem rule_of_forbidden_witness {g : Formula} (mat : gateMatrix g)
    (h : basicWitness (forbidRule g)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ realisesRule D g := by
  obtain ⟨n,R,sat,bad⟩ := h
  have e : localize (neg (globalBox g)) = forbidRule g := by
    simp [localize,forbidRule,(matrix_bound mat).2.2]
  rw [← e] at bad
  obtain ⟨k,D,pos,no⟩ := lift_basic_failure sat bad
  obtain ⟨V,hV⟩ := Classical.not_forall.mp no
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hV
  exact ⟨k,D,pos,⟨x⟩,V,Classical.byContradiction hx⟩

theorem fmp_iff_forbid_rule (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g, gateMatrix g → localDepth (forbidRule g) = 3 →
        ¬ fairFormula (forbidRule g) → basicWitness (forbidRule g) := by
  constructor
  · intro h g mat depth bad
    have basic : inFragment false (forbidRule g) := by
      simp [forbidRule,everywhere,boxHere,inFragment,(matrix_bound mat).1]
    exact (fmp_iff_depth_three u).mp h _ basic depth bad
  intro h
  apply (fmp_iff_local_rules u).mpr
  intro g mat recurrent
  obtain ⟨basic,le,_⟩ := matrix_bound mat
  have shape : inFragment false (forbidRule g) ∧ localDepth (forbidRule g) ≤ 3 := by
    simp [forbidRule,everywhere,boxHere,inFragment,localDepth,basic]
    omega
  have bad : ¬ fairFormula (forbidRule g) := by
    intro fair
    apply recurrent
    refine fairTypical.mono (P := fun _ R => twoSteps R ∧ valid R (forbidRule g))
      (Q := fun _ R => ¬ realisesRule R g)
      (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun _ R => valid R (forbidRule g)) fair_two_steps fair) ?_
    rintro n R ok ⟨⟨x⟩,V,all⟩
    exact ok.2 V x ((everywhere_iff R V x false (fun _ => ok.1) g).mpr all)
  apply rule_of_forbidden_witness mat
  by_cases d : localDepth (forbidRule g) = 3
  · exact h g mat d bad
  exact depth_two_basic_witness shape.1 (by omega) bad

end RandomKripke
