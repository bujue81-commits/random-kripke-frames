import RandomKripke.ColourRecovery

/-! Local rules where hits determine memberships. We keep the first
moment estimate explicit in the statements that depend on it. -/

namespace RandomKripke
open Formula
variable {X : Type} {R : X → X → Prop} {V : Nat → X → Prop}

def ruleRow (M H : Nat → Prop) : Formula → Prop
  | atom i => M i
  | neg a => ¬ ruleRow M H a
  | conj a b => ruleRow M H a ∧ ruleRow M H b
  | dia (atom i) => H i
  | _ => False

def admitsDiagonal (g : Formula) := ∃ M, ruleRow M M g

def determinedRule (g : Formula) :=
  ∀ M N H K, ruleRow M H g → ruleRow N K g →
    (∀ i ∈ matrixLetters g, H i ↔ K i) → ∀ i ∈ matrixLetters g, M i ↔ N i

theorem ruleRow_iff {g : Formula} (mat : gateMatrix g) (x : X)
    {M H : Nat → Prop}
    (mem : ∀ i ∈ matrixLetters g, V i x ↔ M i)
    (hit : ∀ i ∈ matrixLetters g, reaches R (V i) x ↔ H i) :
    holds R V g x ↔ ruleRow M H g := by
  induction g with
  | atom i => exact mem i (by simp [matrixLetters])
  | neg a ih => exact not_congr (ih mat mem hit)
  | conj a b ih jh =>
    exact and_congr (ih mat.1 (fun i h => mem i (List.mem_append_left _ h))
      (fun i h => hit i (List.mem_append_left _ h)))
      (jh mat.2 (fun i h => mem i (List.mem_append_right _ h))
        (fun i h => hit i (List.mem_append_right _ h)))
  | dia a =>
    obtain ⟨i,rfl⟩ := mat
    exact hit i (by simp [matrixLetters])
  | globalBox => exact False.elim mat

theorem code_memberships {α : Type} (l : List α) (V : α → X → Prop) :
    ∃ c : X → Fin (bitChoices l).length,
      ∀ x y, c x = c y ↔ ∀ i ∈ l, V i x ↔ V i y := by
  classical
  let trim := fun (p : α → Prop) i => i ∈ l ∧ p i
  let t := fun x => trim (fun i => V i x)
  let a := (bitChoices l).map trim
  have mem (x) : t x ∈ a := by
    obtain ⟨p,h,e⟩ := bit_choices_cover l (fun i => V i x)
    refine List.mem_map.mpr ⟨p,h,?_⟩
    funext i
    by_cases hi : i ∈ l <;> simp [t,trim,hi,e]
  obtain ⟨k,le,f,inj,all⟩ := index_list a
  have ex (x) := (all _).mp (mem x)
  let c := fun x => Classical.choose (ex x)
  have ok (x) : f (c x) = t x := Classical.choose_spec (ex x)
  have bound : k ≤ (bitChoices l).length := by simpa [a] using le
  refine ⟨fun x => Fin.castLE bound (c x),fun x y => ?_⟩
  constructor
  · intro h i hi
    have eq : c x = c y := Fin.ext (congrArg (fun z : Fin (bitChoices l).length => z.val) h)
    have e := (ok x).symm.trans ((congrArg f eq).trans (ok y))
    have s := congrFun e i
    simpa [t,trim,hi] using (iff_of_eq s)
  intro e
  have eq : t x = t y := by
    funext i
    by_cases hi : i ∈ l <;> simp [t,trim,hi,e]
  exact congrArg (Fin.castLE bound) (inj _ _ ((ok x).trans (eq.trans (ok y).symm)))

theorem rule_gives_recovery {g : Formula} (mat : gateMatrix g) (det : determinedRule g)
    (all : ∀ x, holds R V g x) :
    ∃ c : X → Fin (bitChoices (matrixLetters g)).length, recoverable R c ∧
      ∀ x y, c x = c y ↔ ∀ i ∈ matrixLetters g, V i x ↔ V i y := by
  obtain ⟨c,e⟩ := code_memberships (matrixLetters g) V
  refine ⟨c,?_,e⟩
  have row (x) : ruleRow (fun i => V i x) (fun i => reaches R (V i) x) g :=
    (ruleRow_iff mat x (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp (all x)
  intro x y agree
  apply (e x y).mpr
  apply det _ _ _ _ (row x) (row y)
  intro i hi
  have lift (u v : X) (eq : ∀ j, reaches R (fun z => c z = j) u ↔
      reaches R (fun z => c z = j) v) (h : reaches R (V i) u) : reaches R (V i) v := by
    obtain ⟨z,a,b⟩ := h
    obtain ⟨w,d,t⟩ := (eq _).mp ⟨z,a,rfl⟩
    exact ⟨w,d,((e w z).mp t i hi).mpr b⟩
  exact ⟨lift x y agree,lift y x (fun j => (agree j).symm)⟩

def universalOne (_ _ : Fin 1) := True

theorem universal_one_positive : positiveImage universalOne := by
  intro h
  obtain ⟨n,G,no,step,ext⟩ := fairTypical.possible
    (P := fun _ R => (¬ ∃ f, mapsOnto R universalOne f) ∧ twoSteps R ∧ exactExtensions R 0 True)
    (fairTypical.meet h (fairTypical.meet fair_two_steps (fair_exact_extensions 0 True)))
  obtain ⟨x,_⟩ := ext [] rfl (by simp) (fun _ => False) (fun _ => False)
  refine no ⟨fun _ => 0,fun i => ⟨x,Subsingleton.elim _ _⟩,?_⟩
  intro y i
  obtain ⟨z,e,_⟩ := step y y
  exact ⟨fun _ => ⟨z,e,Subsingleton.elim _ _⟩,fun _ => trivial⟩

theorem diagonal_on_one {g : Formula} (mat : gateMatrix g) (d : admitsDiagonal g) :
    realisesRule universalOne g := by
  obtain ⟨M,h⟩ := d
  refine ⟨⟨0⟩,fun i _ => M i,fun x => (ruleRow_iff mat x (M := M) (H := M)
    (fun _ _ => Iff.rfl) ?_).mpr h⟩
  intro i _
  exact ⟨fun ⟨_,_,p⟩ => p,fun p => ⟨0,trivial,p⟩⟩

theorem determined_diagonal {g : Formula} (mat : gateMatrix g) (det : determinedRule g)
    (step : twoSteps R) (rigid : constantColours R (bitChoices (matrixLetters g)).length)
    (real : realisesRule R g) : admitsDiagonal g := by
  obtain ⟨⟨x⟩,V,all⟩ := real
  obtain ⟨c,hc,e⟩ := rule_gives_recovery mat det all
  refine ⟨fun i => V i x,(ruleRow_iff mat x (fun _ _ => Iff.rfl) ?_).mp (all x)⟩
  intro i hi
  have agree (z) := (e x z).mp (rigid c hc x z) i hi
  obtain ⟨z,edge,_⟩ := step x x
  exact ⟨fun ⟨y,_,p⟩ => (agree y).mpr p,fun p => ⟨z,edge,(agree z).mp p⟩⟩

theorem determined_forbid_iff (limit : recoveryLimit) {g : Formula}
    (mat : gateMatrix g) (det : determinedRule g) :
    fairFormula (forbidRule g) ↔ ¬ admitsDiagonal g := by
  constructor
  · intro fair d
    have sat := (positive_image_iff universalOne (by decide)).mp universal_one_positive
    obtain ⟨⟨x⟩,U,all⟩ := diagonal_on_one mat d
    exact sat _ fair U x ((everywhere_iff universalOne U x false
      (fun _ y _ => ⟨y,trivial,trivial⟩) g).mpr all)
  intro neg
  let b := (bitChoices (matrixLetters g)).length
  refine fairTypical.mono (P := fun _ R => twoSteps R ∧ constantColours R b)
    (Q := fun _ R => valid R (forbidRule g)) (fairTypical.meet fair_two_steps (limit b)) ?_
  intro n R ok V x h
  exact neg (determined_diagonal mat det ok.1 ok.2
    ⟨⟨x⟩,V,(everywhere_iff R V x false (fun _ => ok.1) g).mp h⟩)

theorem fmp_iff_branching_rules (limit : recoveryLimit) (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ g, gateMatrix g → ¬ admitsDiagonal g → ¬ determinedRule g →
        ¬ fairLimit (fun _ R => ¬ realisesRule R g) →
        ∃ (k : Nat) (D : Fin k → Fin k → Prop), positiveImage D ∧ realisesRule D g := by
  constructor
  · exact fun f g mat _ _ => (fmp_iff_local_rules u).mp f g mat
  intro reduced
  apply (fmp_iff_local_rules u).mpr
  intro g mat recurrent
  by_cases d : admitsDiagonal g
  · exact ⟨1,universalOne,universal_one_positive,diagonal_on_one mat d⟩
  by_cases det : determinedRule g
  · let b := (bitChoices (matrixLetters g)).length
    apply False.elim
    apply recurrent
    refine fairTypical.mono (P := fun _ R => twoSteps R ∧ constantColours R b)
      (Q := fun _ R => ¬ realisesRule R g) (fairTypical.meet fair_two_steps (limit b)) ?_
    exact fun _ _ ok real => d (determined_diagonal mat det ok.1 ok.2 real)
  exact reduced g mat d det recurrent

end RandomKripke
