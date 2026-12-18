import RandomKripke.DeterminedRules

/-! Closed simultaneous equations with guarded right sides. Arbitrary
negations and the universal modality are allowed inside a guard. -/

namespace RandomKripke
open Formula

def underGuard : Formula → Prop
  | atom _ => False
  | neg a => underGuard a
  | conj a b => underGuard a ∧ underGuard b
  | dia _ | globalBox _ => True

def closedGuards (l : List Nat) (F : Nat → Formula) :=
  ∀ i ∈ l, underGuard (F i) ∧ ∀ j ∈ matrixLetters (F i), j ∈ l

def guardParts (l : List Nat) (F : Nat → Formula) :=
  l.map atom ++ l.flatMap (fun i => parts (F i))

def guardQuery (l : List Nat) (F : Nat → Formula) (a : Formula) :=
  neg (conj (globalBox (andOver (fun i => gateIff (atom i) (F i)) l)) (neg a))

variable {X : Type} {R : X → X → Prop} {V : Nat → X → Prop}
  {l : List Nat} {F : Nat → Formula} {a : Formula}

def solvesGuards (R : X → X → Prop) (V : Nat → X → Prop)
    (l : List Nat) (F : Nat → Formula) :=
  ∀ x i, i ∈ l → (V i x ↔ holds R V (F i) x)

theorem solves_iff (R : X → X → Prop) (V : Nat → X → Prop) (x : X)
    (l : List Nat) (F : Nat → Formula) :
    holds R V (globalBox (andOver (fun i => gateIff (atom i) (F i)) l)) x ↔
    solvesGuards R V l F := by
  change (∀ y, holds R V (andOver _ _) y) ↔ _
  simp only [and_over_iff,gate_iff,holds,solvesGuards]

theorem guard_congruence {x y : X} (a : Formula)
    (atoms : ¬ underGuard a → ∀ i ∈ matrixLetters a, V i x ↔ V i y)
    (modal : ∀ b ∈ parts a, reaches R (holds R V b) x ↔ reaches R (holds R V b) y) :
    holds R V a x ↔ holds R V a y := by
  induction a with
  | atom i => exact atoms (by simp [underGuard]) i (by simp [matrixLetters])
  | neg a ih =>
    exact not_congr (ih atoms (fun b e => modal b (List.mem_cons_of_mem _ e)))
  | conj a b ih jh =>
    exact and_congr
      (ih (fun no i e => atoms (fun h => no h.1) i (List.mem_append_left _ e))
        (fun g e => modal g (List.mem_cons_of_mem _ (List.mem_append_left _ e))))
      (jh (fun no i e => atoms (fun h => no h.2) i (List.mem_append_right _ e))
        (fun g e => modal g (List.mem_cons_of_mem _ (List.mem_append_right _ e))))
  | dia a => exact modal a (List.mem_cons_of_mem _ (self_part a))
  | globalBox => exact Iff.rfl

theorem guard_solution_constant (closed : closedGuards l F)
    (rigid : constantColours R (bitChoices (guardParts l F)).length)
    (sol : solvesGuards R V l F) : ∀ x y i, i ∈ l → (V i x ↔ V i y) := by
  let p := guardParts l F
  obtain ⟨c,e⟩ := code_memberships p (holds R V)
  have sub (i) (hi : i ∈ l) (b) (hb : b ∈ parts (F i)) : b ∈ p :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hb⟩)
  have recov : recoverable R c := by
    intro x y agree
    have hit (b) (hb : b ∈ p) :
        reaches R (holds R V b) x ↔ reaches R (holds R V b) y := by
      have transfer (u v) (same : ∀ j, reaches R (fun z => c z = j) u ↔
          reaches R (fun z => c z = j) v) (h : reaches R (holds R V b) u) :
          reaches R (holds R V b) v := by
        obtain ⟨z,a,t⟩ := h
        obtain ⟨w,d,q⟩ := (same _).mp ⟨z,a,rfl⟩
        exact ⟨w,d,((e w z).mp q b hb).mpr t⟩
      exact ⟨transfer x y agree,transfer y x (fun _ => (agree _).symm)⟩
    have atomEq (i) (hi : i ∈ l) : V i x ↔ V i y := by
      rw [sol x i hi,sol y i hi]
      exact guard_congruence _ (fun no => False.elim (no (closed i hi).1))
        (fun b hb => hit b (sub i hi b hb))
    apply (e x y).mpr
    intro b hb
    rcases List.mem_append.mp hb with atmem | submem
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp atmem
      exact atomEq i hi
    obtain ⟨i,hi,bi⟩ := List.mem_flatMap.mp submem
    have inc {d g : Formula} (mem : g ∈ parts d) :
        (∀ j ∈ matrixLetters g, j ∈ matrixLetters d) ∧
        (∀ q ∈ parts g, q ∈ parts d) := by
      induction d with
      | atom i => simp [parts] at mem; subst g; exact ⟨fun _ e => e,fun _ e => e⟩
      | neg d ih | dia d ih | globalBox d ih =>
        rcases List.mem_cons.mp mem with rfl | inside
        · exact ⟨fun _ t => t,fun _ t => t⟩
        exact ⟨(ih inside).1,fun _ t => List.mem_cons_of_mem _ ((ih inside).2 _ t)⟩
      | conj d f ih jh =>
        rcases List.mem_cons.mp mem with rfl | inside
        · exact ⟨fun _ t => t,fun _ t => t⟩
        rcases List.mem_append.mp inside with left | right
        · exact ⟨fun _ t => List.mem_append_left _ ((ih left).1 _ t),
            fun _ t => List.mem_cons_of_mem _ (List.mem_append_left _ ((ih left).2 _ t))⟩
        exact ⟨fun _ t => List.mem_append_right _ ((jh right).1 _ t),
          fun _ t => List.mem_cons_of_mem _ (List.mem_append_right _ ((jh right).2 _ t))⟩
    exact guard_congruence _ (fun _ j hj => atomEq _ ((closed i hi).2 j ((inc bi).1 _ hj)))
      (fun d hd => hit _ (sub i hi _ ((inc bi).2 d hd)))
  intro x y i hi
  exact (e x y).mp (rigid c recov x y) (atom i)
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem guard_transfer_to_one (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l) (step : twoSteps R)
    (rigid : constantColours R (bitChoices (guardParts l F)).length)
    (ok : valid universalOne (guardQuery l F a)) : valid R (guardQuery l F a) := by
  intro U x fail
  have sol := (solves_iff _ _ _ _ _).mp fail.1
  have constant := guard_solution_constant closed rigid sol
  let W := fun i (_ : Fin 1) => U i x
  let f := fun (_ : X) => (0 : Fin 1)
  have onto : mapsOnto R universalOne f := by
    refine ⟨fun _ => ⟨x,Subsingleton.elim _ _⟩,?_⟩
    intro u i
    obtain ⟨v,e,_⟩ := step u u
    exact ⟨fun _ => ⟨v,e,Subsingleton.elim _ _⟩,fun _ => trivial⟩
  have same (b : Formula) (incl : ∀ i ∈ matrixLetters b, i ∈ l) (y : X) :
      holds R U b y ↔ holds universalOne W b (f y) := by
    refine Iff.trans ?_ (pullback onto W b y)
    induction b generalizing y with
    | atom i => exact constant y x i (incl _ (by simp [matrixLetters]))
    | neg b ih => exact not_congr (ih incl y)
    | conj b d ih jh =>
      exact and_congr (ih (fun _ h => incl _ (List.mem_append_left _ h)) y)
        (jh (fun _ h => incl _ (List.mem_append_right _ h)) y)
    | dia b ih => exact exists_congr (fun z => and_congr Iff.rfl (ih incl z))
    | globalBox b ih => exact forall_congr' (ih incl)
  refine ok W (f x) ⟨(solves_iff _ _ _ _ _).mpr ?_,
    fun p => fail.2 ((same a letters x).mpr p)⟩
  intro y i hi
  rw [show y = f x from Subsingleton.elim _ _]
  exact (sol x i hi).trans (same _ (closed i hi).2 x)

theorem guarded_query_iff (limit : recoveryLimit) (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l) :
    fairFormula (guardQuery l F a) ↔ valid universalOne (guardQuery l F a) := by
  refine ⟨fun h => (positive_image_iff universalOne (by decide)).mp universal_one_positive _ h,?_⟩
  intro ok
  let b := (bitChoices (guardParts l F)).length
  refine fairTypical.mono (P := fun _ R => twoSteps R ∧ constantColours R b)
    (Q := fun _ R => valid R (guardQuery l F a)) (fairTypical.meet fair_two_steps (limit b)) ?_
  exact fun _ _ h => guard_transfer_to_one closed letters h.1 h.2 ok

theorem guarded_local_query_iff (limit : recoveryLimit) (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l) :
    fairFormula (localize (guardQuery l F a)) ↔
      valid universalOne (localize (guardQuery l F a)) := by
  have step : twoSteps universalOne := fun x _ => ⟨x,trivial,trivial⟩
  rw [fair_localize,localize_valid step]
  exact guarded_query_iff limit closed letters

theorem guarded_counter_one (limit : recoveryLimit) (closed : closedGuards l F)
    (letters : ∀ i ∈ matrixLetters a, i ∈ l) {b : Formula}
    (shape : b = guardQuery l F a ∨ b = localize (guardQuery l F a))
    (outside : ¬ fairFormula b) :
    validatesTheory universalOne fairFormula ∧ ¬ valid universalOne b := by
  refine ⟨(positive_image_iff universalOne (by decide)).mp universal_one_positive,?_⟩
  rcases shape with rfl | rfl
  · exact fun h => outside ((guarded_query_iff limit closed letters).mpr h)
  exact fun h => outside ((guarded_local_query_iff limit closed letters).mpr h)

end RandomKripke
