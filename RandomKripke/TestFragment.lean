import RandomKripke.PaletteReduction

/-! A fixed number of distinct local tests, with all letters and universal
modalities allowed. The two-test probability estimate remains a premise. -/

namespace RandomKripke
open Formula

def testFMP (d : Nat) :=
  ∀ (T : Fin d → Formula) (a : Formula), testsIn T a → ¬ fairFormula a →
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧ ¬ valid S a

def atomicTests (d : Nat) (i : Fin d) := atom i.val

def atomicTestFMP (d : Nat) :=
  ∀ a, testsIn (atomicTests d) a → ¬ fairFormula a →
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧ ¬ valid S a

variable {d : Nat}

theorem test_failure (enough : capacityPrinciple (allTests d))
    {T : Fin d → Formula} {a : Formula} (h : testsIn T a) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := by
  apply capacity_fmp enough h
  intro limit
  apply bad
  refine fairTypical.mono (P := fun m R => ∀ V, allTests d m R (fun i => holds R V (T i)) →
      ∀ x, holds R V a x) (Q := fun _ R => valid R a) limit ?_
  exact fun _ _ ok V x => ok V (Nat.zero_lt_of_lt x.isLt) x

theorem tests_describe {T : Fin d → Formula} {l : List Formula}
    (h : ∀ a ∈ l, testsIn T a) (p) : testsIn T (describeBits l p) := by
  unfold describeBits
  induction l with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons a l ih =>
    refine ⟨?_,ih (fun _ e => h _ (List.mem_cons_of_mem _ e))⟩
    have yes := h a List.mem_cons_self
    by_cases e : p a
    · simpa only [signBit,e,ite_true] using yes
    simpa only [signBit,e,ite_false,testsIn] using yes

theorem atomic_rows_of_test_fmp (h : atomicTestFMP d) (l : List Formula)
    (allowed : ∀ a ∈ l, testsIn (atomicTests d) a) : fairLimit (imageRows true l) := by
  have patterns : ∀ a ∈ observedPatterns l, testsIn (atomicTests d) a := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact tests_describe allowed p
  have crit (p) (bad : ¬ fairFormula (neg (describeBits (observedPatterns l) p))) :
      ∃ (k : Nat) (S : Fin k → Fin k → Prop), positiveImage S ∧
        ¬ valid S (neg (describeBits (observedPatterns l) p)) := by
    obtain ⟨k,S,sat,no⟩ := h (neg (describeBits (observedPatterns l) p)) (tests_describe patterns p) bad
    have hk : 0 < k := by
      apply Classical.byContradiction
      exact fun e => no (fun _ x => False.elim (e (Nat.zero_lt_of_lt x.isLt)))
    exact ⟨k,S,(positive_image_iff _ hk).mpr sat,no⟩
  refine fairTypical.mono (Q := imageRows true l)
    (observations_from_patterns (observedPatterns l) crit) ?_
  intro n G ok A w
  obtain ⟨k,D,U,z,pos,eq⟩ := ok A w
  have rev : observeSame (observedPatterns l) D U z G A w := fun a ha => (eq _ ha).symm
  refine ⟨k,D,U,pos,pattern_transfer eq w,?_,fun _ => pattern_transfer eq⟩
  intro i
  obtain ⟨j,hj⟩ := pattern_transfer rev i
  exact ⟨j,fun a ha => (hj _ ha).symm⟩

theorem colours_of_atomic_tests (h : atomicTestFMP d) : colouredPrinciple (allTests d) := by
  let l := fun b => (List.range (d+b)).map atom ++ (List.range d).map (fun i => dia (atom i))
  apply colours_of_named_rows d l
  · exact fun _ j e => List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr e,rfl⟩)
  · exact fun _ j e => List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr e,rfl⟩)
  intro b
  apply atomic_rows_of_test_fmp h
  intro a ha
  rcases List.mem_append.mp ha with e | e
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    trivial
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  exact ⟨⟨⟨i,List.mem_range.mp hi⟩,rfl⟩,True.intro⟩

theorem test_fmp_iff_colours (d : Nat) : testFMP d ↔ colouredPrinciple (allTests d) := by
  refine ⟨fun h => colours_of_atomic_tests (h (atomicTests d)),?_⟩
  intro rich T a tests bad
  obtain ⟨k,D,sat,no,_⟩ := test_failure (coloured_capacity rich) tests bad
  exact ⟨k,D,sat,no⟩

theorem test_fmp_iff_atomic (d : Nat) : testFMP d ↔ atomicTestFMP d :=
  ⟨fun h => h (atomicTests d),
   fun h => (test_fmp_iff_colours d).mpr (colours_of_atomic_tests h)⟩

theorem all_pair_fmp (rich : colouredPrinciple (allTests 2)) : testFMP 2 :=
  (test_fmp_iff_colours 2).mpr rich

end RandomKripke
