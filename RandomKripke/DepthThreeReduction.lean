import RandomKripke.AlmostSureFMP

/-! The unrestricted finite model problem reduces to an ordinary
depth-three test with a single double box and local Boolean equations.
Auxiliary propositional letters name subformulas of a basic input. -/

namespace RandomKripke
open Formula

deriving instance DecidableEq for Formula

def port (l : List Formula) (a : Formula) : Formula := atom (l.idxOf a)

def gateIff (p q : Formula) : Formula :=
  conj (neg (conj p (neg q))) (neg (conj q (neg p)))

/-- The global constructor is eliminated before this circuit is built. -/
def equations (l : List Formula) : Formula → Formula
  | atom i => gateIff (port l (atom i)) (port l (atom i))
  | neg a => conj (equations l a) (gateIff (port l (neg a)) (neg (port l a)))
  | conj a b => conj (conj (equations l a) (equations l b))
      (gateIff (port l (conj a b)) (conj (port l a) (port l b)))
  | dia a => conj (equations l a) (gateIff (port l (dia a)) (dia (port l a)))
  | globalBox a => equations l a

/-- Only atoms occur under diamonds in the matrix. -/
def gateMatrix : Formula → Prop
  | atom _ => True
  | neg a => gateMatrix a
  | conj a b => gateMatrix a ∧ gateMatrix b
  | dia a => ∃ i, a = atom i
  | globalBox _ => False

def matrixTest (g : Formula) (i : Nat) :=
  neg (conj (everywhere false g) (neg (atom i)))

def matrixGlobal (g : Formula) (i : Nat) :=
  neg (conj (globalBox g) (neg (atom i)))

def compileGlobal (a : Formula) :=
  matrixGlobal (equations (parts a) a) ((parts a).idxOf a)

def compileBasic (a : Formula) :=
  matrixTest (equations (parts a) a) ((parts a).idxOf a)

theorem equations_matrix (l : List Formula) (a : Formula) :
    gateMatrix (equations l a) := by
  induction a <;> simp_all [equations, gateIff, port, gateMatrix]

theorem matrix_bound {g : Formula} (h : gateMatrix g) :
    inFragment false g ∧ localDepth g ≤ 1 ∧ localize g = g := by
  induction g with
  | atom => simp [inFragment,localDepth,localize]
  | neg a ih =>
    obtain ⟨b,d,e⟩ := ih h
    simp [inFragment,localDepth,localize,b,d,e]
  | conj a b ih jh =>
    obtain ⟨u,v,w⟩ := ih h.1
    obtain ⟨r,s,t⟩ := jh h.2
    simp [inFragment,localDepth,localize,u,w,r,t]
    omega
  | dia a =>
    obtain ⟨i,rfl⟩ := h
    simp [inFragment,localDepth,localize]
  | globalBox => exact False.elim h

theorem matrix_depth {g : Formula} (h : gateMatrix g) (i : Nat) :
    inFragment false (matrixTest g i) ∧ localDepth (matrixTest g i) ≤ 3 ∧
      localize (matrixGlobal g i) = matrixTest g i := by
  obtain ⟨b,d,e⟩ := matrix_bound h
  simp [matrixGlobal,matrixTest,everywhere,boxHere,inFragment,localDepth,localize,b,e]
  omega

variable {X : Type} {R : X → X → Prop}

theorem gate_iff (R : X → X → Prop) (W : Nat → X → Prop) (a b : Formula) (x : X) :
    holds R W (gateIff a b) x ↔ (holds R W a x ↔ holds R W b x) := by
  simp only [gateIff,holds]
  grind

theorem read_equations (W : Nat → X → Prop) (l : List Formula) {a : Formula}
    (basic : inFragment false a) (ok : ∀ z, holds R W (equations l a) z) (x : X) :
    holds R W (port l a) x ↔ holds R (fun i => W (l.idxOf (atom i))) a x := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg a ih =>
    exact ((gate_iff _ _ _ _ _).mp (ok x).2).trans
      (not_congr (ih basic (fun z => (ok z).1) x))
  | conj a b ih jh =>
    exact ((gate_iff _ _ _ _ _).mp (ok x).2).trans
      (and_congr (ih basic.1 (fun z => (ok z).1.1) x)
        (jh basic.2 (fun z => (ok z).1.2) x))
  | dia a ih =>
    exact ((gate_iff _ _ _ _ _).mp (ok x).2).trans
      (exists_congr (fun y => and_congr Iff.rfl (ih basic (fun z => (ok z).1) y)))
  | globalBox => exact False.elim (Bool.false_ne_true basic.1)

def encodeTruth (R : X → X → Prop) (V : Nat → X → Prop) (l : List Formula)
    (i : Nat) (x : X) := ∃ a, l[i]? = some a ∧ holds R V a x

theorem read_port (V : Nat → X → Prop) {l : List Formula} {a : Formula}
    (ha : a ∈ l) (x : X) :
    holds R (encodeTruth R V l) (port l a) x ↔ holds R V a x := by
  have lt := List.idxOf_lt_length_iff.mpr ha
  simp [port,holds,encodeTruth,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]


theorem write_equations (V : Nat → X → Prop) {l : List Formula} {a : Formula}
    (basic : inFragment false a) (incl : ∀ b ∈ parts a, b ∈ l) (x : X) :
    holds R (encodeTruth R V l) (equations l a) x := by
  induction a with
  | atom => exact (gate_iff _ _ _ _ _).mpr Iff.rfl
  | neg a ih =>
    have sub (b) (h : b ∈ parts a) := incl b (List.mem_cons_of_mem _ h)
    refine ⟨ih basic sub,(gate_iff _ _ _ _ _).mpr ?_⟩
    exact (read_port V (incl _ (self_part _)) x).trans
      (not_congr (read_port V (sub _ (self_part _)) x).symm)
  | conj a b ih jh =>
    have sa (p) (h : p ∈ parts a) := incl p (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have sb (p) (h : p ∈ parts b) := incl p (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    refine ⟨⟨ih basic.1 sa,jh basic.2 sb⟩,(gate_iff _ _ _ _ _).mpr ?_⟩
    exact (read_port V (incl _ (self_part _)) x).trans
      (and_congr (read_port V (sa _ (self_part _)) x).symm
        (read_port V (sb _ (self_part _)) x).symm)
  | dia a ih =>
    have sub (b) (h : b ∈ parts a) := incl b (List.mem_cons_of_mem _ h)
    refine ⟨ih basic sub,(gate_iff _ _ _ _ _).mpr ?_⟩
    exact (read_port V (incl _ (self_part _)) x).trans
      (exists_congr (fun y => and_congr Iff.rfl (read_port V (sub _ (self_part _)) y).symm))
  | globalBox => exact False.elim (Bool.false_ne_true basic.1)

/-- Equivalence of frame validity, allowing the valuation to change. -/
theorem compile_valid {a : Formula} (basic : inFragment false a) :
    valid R (compileGlobal a) ↔ valid R a := by
  constructor
  · intro h V x
    apply Classical.byContradiction
    intro bad
    apply h (encodeTruth R V (parts a)) x
    exact ⟨fun y => write_equations V basic (fun _ e => e) y,
      fun yes => bad ((read_port V (self_part a) x).mp yes)⟩
  intro h W x e
  exact e.2 ((read_equations W (parts a) basic e.1 x).mpr (h _ _))

theorem compile_local {a : Formula} (basic : inFragment false a) (step : twoSteps R) :
    valid R (compileBasic a) ↔ valid R a := by
  have eq : localize (compileGlobal a) = compileBasic a :=
    (matrix_depth (equations_matrix (parts a) a) _).2.2
  rw [← eq]
  exact (localize_valid step _).trans (compile_valid basic)

theorem fair_compile {a : Formula} (basic : inFragment false a) :
    fairFormula (compileGlobal a) ↔ fairFormula a := by
  constructor
  · exact fun h => fairTypical.mono (P := fun _ R => valid R (compileGlobal a))
      (Q := fun _ R => valid R a) h (fun _ _ => (compile_valid basic).mp)
  exact fun h => fairTypical.mono (P := fun _ R => valid R a)
    (Q := fun _ R => valid R (compileGlobal a)) h (fun _ _ => (compile_valid basic).mpr)

def basicWitness (a : Formula) :=
  ∃ (n : Nat) (R : Fin n → Fin n → Prop), validatesTheory R (almostSureLogic false) ∧
    ¬ valid R a

def matrixProperty :=
  ∀ (g : Formula) (i : Nat), gateMatrix g → ¬ fairFormula (matrixTest g i) →
    basicWitness (matrixTest g i)

theorem fmp_iff_matrix (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ matrixProperty := by
  constructor
  · intro prop g i good bad
    have basic := (matrix_depth good i).1
    have low := (almost_sure_fmp_iff false).mpr ((almost_sure_fmp_iff u).mp prop)
    exact low _ basic (fun h => bad h.2)
  intro prop
  apply (almost_sure_fmp_iff u).mpr
  intro a bad
  have basic := localize_basic a
  let b := localize a
  have un : ¬ fairFormula (compileGlobal b) := fun h =>
    bad ((fair_localize a).mp ((fair_compile basic).mp h))
  have shape := equations_matrix (parts b) b
  have eq : localize (compileGlobal b) = compileBasic b := (matrix_depth shape _).2.2
  have low : ¬ fairFormula (compileBasic b) := by
    rw [← eq]
    exact fun h => un ((fair_localize _).mp h)
  obtain ⟨n,R,sat,fail⟩ := prop _ _ shape low
  have no : ¬ valid R (localize (compileGlobal b)) := by rw [eq]; exact fail
  obtain ⟨k,D,pos,counter⟩ := lift_basic_failure sat no
  have step : twoSteps D := centre_two_steps
    (Classical.byContradiction fun h => pos (fair_noncentral_zero D h))
  exact ⟨k,D,pos,fun h => counter ((compile_valid basic).mpr ((localize_valid step a).mpr h))⟩

theorem depth_two_basic_witness {a : Formula} (basic : inFragment false a)
    (le : localDepth a ≤ 2) (bad : ¬ fairFormula a) : basicWitness a := by
  obtain ⟨n,_,R,sat,no,_⟩ := depth_two_fmp basic le (fun h => bad h.2)
  exact ⟨n,R,fun b hb => sat b hb.2,no⟩

theorem fmp_iff_depth_three (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
      ∀ a, inFragment false a → localDepth a = 3 → ¬ fairFormula a → basicWitness a := by
  constructor
  · intro prop a basic _ bad
    have low := (almost_sure_fmp_iff false).mpr ((almost_sure_fmp_iff u).mp prop)
    exact low a basic (fun h => bad h.2)
  intro three
  apply (fmp_iff_matrix u).mpr
  intro g i good bad
  obtain ⟨basic,bound,_⟩ := matrix_depth good i
  by_cases h : localDepth (matrixTest g i) = 3
  · exact three _ basic h bad
  exact depth_two_basic_witness basic (by omega) bad

theorem obstruction_depth_three (u : Bool) :
    ¬ finiteFrameProperty u (almostSureLogic u) ↔
      ∃ (g : Formula) (i : Nat), gateMatrix g ∧ localDepth (matrixTest g i) = 3 ∧
        ¬ fairFormula (matrixTest g i) ∧ ¬ basicWitness (matrixTest g i) := by
  rw [fmp_iff_matrix]
  constructor
  · intro no
    obtain ⟨g,h⟩ := Classical.not_forall.mp no
    obtain ⟨i,h⟩ := Classical.not_forall.mp h
    obtain ⟨good,h⟩ := Classical.not_imp.mp h
    obtain ⟨bad,fail⟩ := Classical.not_imp.mp h
    refine ⟨g,i,good,?_,bad,fail⟩
    obtain ⟨basic,bound,_⟩ := matrix_depth good i
    apply Classical.byContradiction
    intro ne
    exact fail (depth_two_basic_witness basic (by omega) bad)
  rintro ⟨g,i,good,_,bad,fail⟩ prop
  exact fail (prop _ _ good bad)


end RandomKripke
