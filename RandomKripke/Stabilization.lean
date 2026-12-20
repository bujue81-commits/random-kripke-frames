import RandomKripke.Refinement
import RandomKripke.ShallowInterpolation

/-! Replace the size bound by a stopping time for the refinement of the
valuation on just the letters of the formula. -/
namespace RandomKripke
open Formula

variable {X : Type} {R : X → X → Prop} {V : Nat → X → Prop}
  {d m n : Nat} {a : Formula}

/-- Once a round produces no split, no later round can split any class. -/
theorem stable_refinement (stable : colourStable R V d) (j : Nat) (x y : X)
    (eq : refineColour R V d x = refineColour R V d y) :
    refineColour R V j x = refineColour R V j y := by
  induction j generalizing x y with
  | zero =>
    funext p
    exact refine_atoms eq p
  | succ j ih =>
    have lift (s t : X) (same : refineColour R V d s = refineColour R V d t)
        (c : StageColour j) (hit : ∃ z, R s z ∧ refineColour R V j z = c) :
        ∃ z, R t z ∧ refineColour R V j z = c := by
      obtain ⟨z,e,rfl⟩ := hit
      obtain ⟨w,b,h⟩ := (refine_hits (stable _ _ same) (refineColour R V d z)).mp ⟨z,e,rfl⟩
      exact ⟨w,b,ih _ _ h⟩
    rw [refineColour,refineColour,ih x y eq]
    apply congrArg (Prod.mk _)
    funext c
    exact propext ⟨lift _ _ eq c,lift _ _ eq.symm c⟩

theorem stable_later (stable : colourStable R V d) (le : d ≤ m) :
    colourStable R V m := by
  have drop (k : Nat) (lo : d ≤ k) (x y : X)
      (eq : refineColour R V k x = refineColour R V k y) :
      refineColour R V d x = refineColour R V d y := by
    induction k with
    | zero => obtain rfl : d = 0 := by omega
              exact eq
    | succ k ih =>
      by_cases e : d = k+1
      · exact e ▸ eq
      exact ih (by omega) (refine_previous eq)
  exact fun x y h => stable_refinement stable _ x y (drop m le _ _ h)

theorem supported_bit_choice (l : List X) (p : X → Prop) (sub : ∀ x, p x → x ∈ l) :
    p ∈ bitChoices l := by
  have confined (s : List X) : ∀ q ∈ bitChoices s, ∀ x, q x → x ∈ s := by
    induction s with
    | nil => simp [bitChoices]
    | cons y s ih =>
      intro q mem x
      rw [bitChoices,List.mem_append] at mem
      rcases mem with left | right
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
        rintro (rfl|e)
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (ih _ hr _ e)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
      exact fun e => List.mem_cons_of_mem _ (ih _ hr _ e.2)
  obtain ⟨q,hq,eq⟩ := bit_choices_cover l p
  have same : q = p := by
    funext x
    exact propext ⟨fun h => (eq x (confined _ _ hq x h)).mp h,
      fun h => (eq x (sub x h)).mpr h⟩
  exact same ▸ hq

noncomputable def stageList (a : Formula) : (d : Nat) → List (StageColour d)
  | 0 => bitChoices (atomList a)
  | d+1 => grid (stageList a d) (bitChoices (stageList a d))

def onAlphabet (a : Formula) (V : Nat → X → Prop) :=
  ∀ p x, V p x → p ∈ atomList a

theorem stage_mem (sub : onAlphabet a V) (d : Nat) (x : X) :
    refineColour R V d x ∈ stageList a d := by
  induction d generalizing x with
  | zero => exact supported_bit_choice _ (fun p => V p x) (fun p => sub p x)
  | succ d ih =>
    rw [stageList,refineColour]
    apply (grid_mem _ _ _).mpr
    refine ⟨ih x,supported_bit_choice _ _ ?_⟩
    rintro c ⟨y,_,rfl⟩
    exact ih y

theorem stable_colour_bound (sub : onAlphabet a V) (stable : colourStable R V d)
    (j : Nat) : colourBound R V j (stageList a d).length := by
  intro l diff
  have nodup : (l.map (refineColour R V d)).Nodup :=
    List.pairwise_map.mpr (diff.imp (fun h eq => h (stable_refinement stable j _ _ eq)))
  have subset : l.map (refineColour R V d) ⊆ stageList a d := by
    intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact stage_mem sub _ x
  simpa using nodup.length_le_of_subset subset

def stableFailure (a : Formula) (d : Nat) : LabelledEvent :=
  fun _ R => ∃ V x, ¬ holds R V a x ∧ onAlphabet a V ∧ colourStable R V d

theorem stable_failure_of_image {T : Fin m → Fin m → Prop}
    {R : Fin n → Fin n → Prop} {f : Fin n → Fin m}
    (hf : mapsOnto R T f) (bad : ¬ valid T a) : stableFailure a m n R := by
  obtain ⟨W,fail⟩ := Classical.not_forall.mp bad
  obtain ⟨i,hi⟩ := Classical.not_forall.mp fail
  obtain ⟨x,rfl⟩ := hf.1 i
  let U := fun p y => p ∈ atomList a ∧ W p y
  have agree : holds T U a (f x) ↔ holds T W a (f x) := by
    apply agree_on_letters _ (in_own_alphabet a)
    intro p hp y
    exact ⟨And.right,fun w => ⟨(atom_list_iff _ _).mpr hp,w⟩⟩
  obtain ⟨_,_,_,_,_,_,_,d,lt,h⟩ :=
    refinement_quotient x (colour_bound_image hf U m)
  exact ⟨_,x,fun w => hi (agree.mp ((pullback hf U _ _).mp w)),
    fun _ _ e => e.1,stable_later h (Nat.le_of_lt lt)⟩

theorem stable_failure_bound {R : Fin n → Fin n → Prop} (h : stableFailure a d n R) :
    refinedFailure a (stageList a d).length n R := by
  obtain ⟨V,x,hx,sub,stable⟩ := h
  exact ⟨V,x,hx,stable_colour_bound sub stable _⟩

/-- A fixed number of rounds is sufficient, with an explicit order bound. -/
theorem positive_of_stable_failure
    (h : ¬ fairLimit (fun n R => ¬ stableFailure a d n R)) :
    ∃ k, k ≤ (stageList a d).length ∧
      ∃ T : Fin k → Fin k → Prop, positiveImage T ∧ ¬ valid T a := by
  apply (bounded_refutation_iff _ _).mpr
  intro lim
  apply h
  apply fairTypical.mono (P := fun n R => ¬ refinedFailure a (stageList a d).length n R)
    (Q := fun n R => ¬ stableFailure a d n R) lim
  exact fun _ _ no e => no (stable_failure_bound e)

theorem positive_refutation_iff_stable (a : Formula) :
    (∃ (m : Nat) (T : Fin m → Fin m → Prop), positiveImage T ∧ ¬ valid T a) ↔
    ∃ d, ¬ fairLimit (fun n R => ¬ stableFailure a d n R) := by
  constructor
  · rintro ⟨m,T,pos,bad⟩
    refine ⟨m,fun lim => pos ?_⟩
    apply fairTypical.mono (P := fun n R => ¬ stableFailure a m n R)
      (Q := fun _ R => ¬ ∃ f, mapsOnto R T f) lim
    rintro n R no ⟨f,hf⟩
    exact no (stable_failure_of_image hf bad)
  rintro ⟨d,h⟩
  obtain ⟨m,_,T,hT⟩ := positive_of_stable_failure h
  exact ⟨m,T,hT⟩

theorem fmp_stabilization_iff (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
    ∀ a, ¬ fairFormula a → ∃ d, ¬ fairLimit (fun n R => ¬ stableFailure a d n R) := by
  rw [almost_sure_fmp_iff]
  exact forall_congr' (fun a => imp_congr_right (fun _ => positive_refutation_iff_stable a))

end RandomKripke
