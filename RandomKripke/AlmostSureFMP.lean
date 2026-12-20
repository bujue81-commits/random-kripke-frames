import RandomKripke.DepthTwo

/-! A common finite-image criterion for the two finite model property
questions. Positive limsup is essential. No convergence law is assumed. -/

namespace RandomKripke
open Formula

variable {n m : Nat}

/-- Equivalently, the image probability has strictly positive limsup. -/
def positiveImage (S : Fin m → Fin m → Prop) :=
  ¬ fairLimit (fun _ R => ¬ ∃ f, mapsOnto R S f)

theorem positive_image_iff (S : Fin m → Fin m → Prop) (hm : 0 < m) :
    positiveImage S ↔ validatesTheory S fairFormula := by
  constructor
  · intro pos a ha
    apply Classical.byContradiction
    intro bad
    apply pos
    apply fairTypical.mono (P := fun _ R => valid R a)
      (Q := fun _ R => ¬ ∃ f, mapsOnto R S f) ha
    rintro _ _ h ⟨f,hf⟩
    exact bad (image_valid hf h)
  intro sat zero
  have hc : fairFormula (characteristic true S) := by
    apply fairTypical.mono (P := fun _ R => ¬ ∃ f, mapsOnto R S f)
      (Q := fun _ R => valid R (characteristic true S)) zero
    intro n R h
    exact Classical.byContradiction (fun bad =>
      h ((characteristic_iff true (by simp) S hm).mp bad))
  apply (characteristic_iff true (by simp) S hm).mpr _ (sat _ hc)
  refine ⟨id,fun i => ⟨i,rfl⟩,?_⟩
  intro i j
  simp

def localize : Formula → Formula
  | atom i => atom i
  | neg a => neg (localize a)
  | conj a b => conj (localize a) (localize b)
  | dia a => dia (localize a)
  | globalBox a => everywhere false (localize a)

theorem localize_basic (a : Formula) : inFragment false (localize a) := by
  induction a with
  | atom => trivial
  | neg _ ih | dia _ ih | globalBox _ ih => exact ih
  | conj _ _ ih jh => exact ⟨ih,jh⟩

theorem localize_valid {X : Type} {R : X → X → Prop} (ht : twoSteps R) (a : Formula) :
    valid R (localize a) ↔ valid R a := by
  apply forall_congr'
  intro V
  apply forall_congr'
  intro x
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg _ ih => exact not_congr (ih x)
  | conj _ _ ih jh => exact and_congr (ih x) (jh x)
  | dia _ ih => exact exists_congr (fun y => and_congr Iff.rfl (ih y))
  | globalBox a ih =>
    rw [localize,everywhere_iff _ _ _ _ (fun _ => ht)]
    exact forall_congr' ih

theorem fair_localize (a : Formula) : fairFormula (localize a) ↔ fairFormula a := by
  have lift (b c : Formula) (h : ∀ n (R : Fin n → Fin n → Prop),
      twoSteps R → valid R b → valid R c) (hb : fairFormula b) : fairFormula c := by
    apply fairTypical.mono (P := fun _ R => twoSteps R ∧ valid R b)
      (Q := fun _ R => valid R c)
      (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun _ R => valid R b) fair_two_steps hb)
    exact fun n R e => h n R e.1 e.2
  exact ⟨lift _ _ (fun _ _ ht => (localize_valid ht a).mp),
    lift _ _ (fun _ _ ht => (localize_valid ht a).mpr)⟩

/-- In the basic language a finite validating frame may have several
components. Retain the one containing the failure point. -/
theorem lift_basic_failure {R : Fin n → Fin n → Prop}
    (sat : validatesTheory R (almostSureLogic false))
    {a : Formula} (bad : ¬ valid R (localize a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), positiveImage S ∧ ¬ valid S a := by
  have hs : valid R stableBox := sat _
    ⟨by simp [stableBox,boxHere,everywhere,inFragment],
      fair_base_validity bit_frame_extensions (stable_base bit_frame_extensions)⟩
  obtain ⟨self,step⟩ := cone_structure hs
  obtain ⟨V,hV⟩ := Classical.not_forall.mp bad
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hV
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
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨m,S,(positive_image_iff S hm).mpr ?_,?_⟩
  · intro b hb
    apply (localize_valid ht b).mp
    intro W j
    let U := fun p y => ∃ t, e t = y ∧ W p t
    have agree (p t) : U p (e t) ↔ W p t := by
      constructor
      · rintro ⟨d,eq,hd⟩
        exact inj d t eq ▸ hd
      exact fun h => ⟨t,rfl,h⟩
    exact (restrict_basic closed U W agree (localize_basic b) j).mp
      (sat _ ⟨localize_basic b,(fair_localize b).mpr hb⟩ U _)
  intro hv
  apply hx
  rw [← hi]
  exact (restrict_basic closed V (fun p t => V p (e t)) (fun _ _ => Iff.rfl)
    (localize_basic a) i).mpr ((localize_valid ht a).mpr hv _ i)

def fixedImageCriterion :=
  ∀ a, ¬ fairFormula a → ∃ (m : Nat) (S : Fin m → Fin m → Prop),
    positiveImage S ∧ ¬ valid S a

theorem almost_sure_fmp_iff (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ fixedImageCriterion := by
  constructor
  · intro prop a bad
    cases u with
    | false =>
      obtain ⟨n,R,sat,fail⟩ := prop _ (localize_basic a)
        (fun h => bad ((fair_localize a).mp h.2))
      exact lift_basic_failure sat fail
    | true =>
      have all (b) : inFragment true b := by
        induction b with
        | atom => trivial
        | neg _ ih | dia _ ih => exact ih
        | globalBox _ ih => exact ⟨rfl,ih⟩
        | conj _ _ ih jh => exact ⟨ih,jh⟩
      obtain ⟨m,S,sat,fail⟩ := prop a (all a) (fun h => bad h.2)
      have pos : 0 < m := Classical.byContradiction (fun no =>
        fail (fun _ i => False.elim (no (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))
      exact ⟨m,S,(positive_image_iff S pos).mpr (fun b hb => sat b ⟨all _,hb⟩),fail⟩
  intro crit a frag bad
  obtain ⟨m,S,h,fail⟩ := crit a (fun ha => bad ⟨frag,ha⟩)
  have pos : 0 < m := Classical.byContradiction (fun no =>
    fail (fun _ i => False.elim (no (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))
  exact ⟨m,S,fun b hb => (positive_image_iff S pos).mp h b hb.2,fail⟩

theorem fmp_languages :
    finiteFrameProperty false (almostSureLogic false) ↔
    finiteFrameProperty true (almostSureLogic true) :=
  (almost_sure_fmp_iff false).trans (almost_sure_fmp_iff true).symm

theorem fair_all_list {X : Type} (l : List X) (P : X → LabelledEvent)
    (h : ∀ x ∈ l, fairLimit (P x)) :
    fairLimit (fun n R => ∀ x ∈ l, P x n R) := by
  induction l with
  | nil =>
    apply fairTypical.mono (P := fun _ R => twoSteps R)
      (Q := fun n R => ∀ x ∈ ([] : List X), P x n R) fair_two_steps
    simp
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact fairTypical.meet (P := P x) (Q := fun n R => ∀ x ∈ l, P x n R) h.1 (ih h.2)

def smallImagesAgree (a : Formula) (d : Nat) : LabelledEvent :=
  fun _ R => ∀ m, m ≤ d → ∀ S : Fin m → Fin m → Prop, (∃ f, mapsOnto R S f) → valid S a

theorem bounded_images_limit (a : Formula) (d : Nat)
    (h : ∀ m, m ≤ d → ∀ S : Fin m → Fin m → Prop, positiveImage S → valid S a) :
    fairLimit (smallImagesAgree a d) := by
  let P := fun m => (fun _ R => ∀ S : Fin m → Fin m → Prop,
    (∃ f, mapsOnto R S f) → valid S a : LabelledEvent)
  have atSize (m) (le : m ≤ d) : fairLimit (P m) := by
    let l := grid (List.finRange m) (List.finRange m)
    let U := fun (t : Fin m × Fin m → Prop) (i j) => t (i,j)
    let Q := fun t => (fun _ R => (∃ f, mapsOnto R (U t) f) → valid (U t) a : LabelledEvent)
    have each (t) (_ : t ∈ bitChoices l) : fairLimit (Q t) := by
      by_cases hv : valid (U t) a
      · exact fairTypical.mono (P := fun _ R => twoSteps R) (Q := Q t)
          fair_two_steps (fun _ _ _ _ => hv)
      have zero : fairLimit (fun _ R => ¬ ∃ f, mapsOnto R (U t) f) :=
        Classical.byContradiction (fun pos => hv (h _ le _ pos))
      exact fairTypical.mono (P := fun _ R => ¬ ∃ f, mapsOnto R (U t) f)
        (Q := Q t) zero (fun _ _ no he => False.elim (no he))
    apply fairTypical.mono (P := fun n R => ∀ t ∈ bitChoices l, Q t n R)
      (Q := P m) (fair_all_list _ _ each)
    intro n R all S
    obtain ⟨t,ht,eq⟩ := bit_choices_cover l (fun e => S e.1 e.2)
    have same : U t = S := by
      funext i j
      exact propext (eq (i,j) ((grid_mem _ _ _).mpr ⟨List.mem_finRange _,List.mem_finRange _⟩))
    rw [← same]
    exact all t ht
  apply fairTypical.mono (P := fun n R => ∀ m ∈ List.range (d+1), P m n R)
    (Q := smallImagesAgree a d)
    (fair_all_list _ _ (fun m hm => atSize m (Nat.le_of_lt_succ (List.mem_range.mp hm))))
  exact fun _ _ all m le => all m (List.mem_range.mpr (by omega))

theorem small_images_limit (a : Formula) (d : Nat)
    (h : ∀ (m : Nat) (S : Fin m → Fin m → Prop), positiveImage S → valid S a) :
    fairLimit (smallImagesAgree a d) :=
  bounded_images_limit a d (fun m _ => h m)

/-- Failure of the finite model property is equivalent to one formula
whose failures persist but escape every fixed finite image size. -/
theorem fmp_failure_iff (u : Bool) :
    ¬ finiteFrameProperty u (almostSureLogic u) ↔
      ∃ a, ¬ fairFormula a ∧ ∀ d, fairLimit (smallImagesAgree a d) := by
  rw [almost_sure_fmp_iff]
  constructor
  · intro no
    obtain ⟨a,h⟩ := Classical.not_forall.mp no
    have bad := (Classical.not_imp.mp h).1
    refine ⟨a,bad,fun d => small_images_limit a d ?_⟩
    intro m S pos
    exact Classical.byContradiction (fun fail => h (fun _ => ⟨m,S,pos,fail⟩))
  rintro ⟨a,bad,agree⟩ crit
  obtain ⟨m,S,pos,fail⟩ := crit a bad
  apply pos
  exact fairTypical.mono (P := smallImagesAgree a m)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R S f) (agree m)
    (fun _ _ all he => fail (all m (Nat.le_refl _) S he))

end RandomKripke
