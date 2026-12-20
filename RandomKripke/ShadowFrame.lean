import RandomKripke.ShadowOverlap
import RandomKripke.SignedExtensions

/-! Complete the core with one ordinary vertex and two vertices per
core group recording a single missing direction. -/
namespace RandomKripke

abbrev ShadowTag (m : Nat) := Option (Bool × Fin m)
abbrev ShadowPoint (m : Nat) := Fin m ⊕ ShadowTag m

variable {n m a b : Nat}

def shadowFrame (E : Omissions m) : ShadowPoint m → ShadowPoint m → Prop
  | .inl i, .inl j => (i,j) ∉ E
  | .inl i, .inr q => q ≠ some (true,i)
  | .inr q, .inl j => q ≠ some (false,j)
  | .inr _, .inr _ => True

def shadowTags (m : Nat) : List (ShadowTag m) :=
  none :: (grid [false,true] (List.finRange m)).map some

theorem shadow_tags_cover (q : ShadowTag m) : q ∈ shadowTags m := by
  rcases q with _|⟨b,i⟩
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b,i),
    (grid_mem _ _ _).mpr ⟨by cases b <;> simp,List.mem_finRange i⟩,rfl⟩)

theorem shadow_tags_length (m : Nat) : (shadowTags m).length = 2*m+1 := by
  simp [shadowTags,grid_length]

def shadowDest (q : ShadowTag m) : Option (Fin m) := q.map Prod.snd
def shadowIn (q : ShadowTag m) := (q.map Prod.fst).getD false

variable (P : PoolLayout n m a b) (s : Selection m a b)
def shadowLine (q : ShadowTag m) (y : Fin n) : EdgeList n :=
  (hitList P s (shadowDest q)).map (fun x => if shadowIn q then (x,y) else (y,x))

theorem shadow_line_length (q : ShadowTag m) (y : Fin n) :
    (shadowLine P s q y).length = a := by rw [shadowLine,List.length_map,hit_length]

theorem shadow_line_nodup (q : ShadowTag m) (y : Fin n) : (shadowLine P s q y).Nodup := by
  apply mapped_nodup _ (hit_nodup _ _ _)
  intro i j
  split <;> simp

theorem shadow_line_mem {q : ShadowTag m} {x y z : Fin n} :
    (x,z) ∈ shadowLine P s q y ↔
    (if shadowIn q then z = y ∧ x ∈ hitList P s (shadowDest q)
     else x = y ∧ z ∈ hitList P s (shadowDest q)) := by
  unfold shadowLine
  cases shadowIn q <;> simp <;> grind

theorem shadow_fibre_iff {y : Fin n} {i : Fin m} :
    fibreLabel P s y = some i ↔ y ∈ hitList P s (some i) := by
  refine ⟨fun h => ?_,hit_label P s _ y⟩
  obtain ⟨j,rfl⟩ := label_some P s h
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

theorem shadow_edges_iff (E : Omissions m) (x y : Fin n) :
    (x,y) ∈ shadowEdges P E s ↔ ∃ i j, fibreLabel P s x = some i ∧
      fibreLabel P s y = some j ∧ (i,j) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hh,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,_,label_chosen P s u,label_chosen P s v,(shadow_slots_mem E (u,v)).mp hh⟩
  rintro ⟨i,j,hi,hj,e⟩
  obtain ⟨u,rfl⟩ := label_some P s hi
  obtain ⟨v,rfl⟩ := label_some P s hj
  exact List.mem_map.mpr ⟨((i,u),(j,v)),(shadow_slots_mem E _).mpr e,rfl⟩

def shadowTarget (q : ShadowTag m) (x : Fin n) :=
  ∀ i, fibreLabel P s x = some i → q ≠ some (true,i)

def shadowDouble (w : FairWord n) :=
  ∃ y, fibreLabel P s y = none ∧ ∃ q r, q ≠ r ∧
    absent (shadowLine P s q y) w ∧ absent (shadowLine P s r y) w

def shadowHole (w : FairWord n) :=
  ∃ (x : Fin n) (q : ShadowTag m), shadowTarget P s q x ∧
    ¬ ∃ y, fibreLabel P s y = none ∧ fairRows n w x y ∧ absent (shadowLine P s q y) w

variable (E : Omissions m)
def shadowInternal (w : FairWord n) :=
  ∃ (u : Slot m a) (j : Fin m), (u.1,j) ∉ E ∧
    missesRow (chosen P s u) (hitList P s (some j)) w

def shadowReady (w : FairWord n) := shadowStart P E s w ∧
  ¬ (shadowInternal P s E w ∨ shadowDouble P s w ∨ shadowHole P s w)

open Classical in
noncomputable def shadowLabel (w : FairWord n) (y : Fin n) : ShadowPoint m :=
  match fibreLabel P s y with
  | some i => .inl i
  | none => .inr (if h : ∃ q, absent (shadowLine P s q y) w then Classical.choose h else none)

variable {P s E} {w : FairWord n}

theorem shadow_core_iff {x : Fin n} {i : Fin m} :
    shadowLabel P s w x = .inl i ↔ fibreLabel P s x = some i := by
  unfold shadowLabel
  cases fibreLabel P s x <;> simp

theorem shadow_tag_of_miss (single : ¬ shadowDouble P s w) {y : Fin n}
    (out : fibreLabel P s y = none) {q : ShadowTag m} (miss : absent (shadowLine P s q y) w) :
    shadowLabel P s w y = .inr q := by
  have h : ∃ r, absent (shadowLine P s r y) w := ⟨q,miss⟩
  have eq : Classical.choose h = q := Classical.byContradiction
    (fun ne => single ⟨y,out,_,q,ne,Classical.choose_spec h,miss⟩)
  simp [shadowLabel,out,h,eq]

theorem shadow_outer {y : Fin n} {q : ShadowTag m} (tag : shadowLabel P s w y = .inr q) :
    fibreLabel P s y = none ∧ (q ≠ none → absent (shadowLine P s q y) w) := by
  unfold shadowLabel at tag
  cases h : fibreLabel P s y with
  | some i => simp [h] at tag
  | none =>
    refine ⟨rfl,?_⟩
    simp only [h,Sum.inr.injEq] at tag
    split at tag
    · rename_i ex
      rw [← tag]
      exact fun _ => Classical.choose_spec ex
    simp [← tag]

theorem shadow_target_iff (E : Omissions m) (x : Fin n) (q : ShadowTag m) :
    shadowFrame E (shadowLabel P s w x) (.inr q) ↔ shadowTarget P s q x := by
  cases h : shadowLabel P s w x with
  | inl i => simp [shadowFrame,shadowTarget,shadow_core_iff.mp h]
  | inr t => simp [shadowFrame,shadowTarget,(shadow_outer h).1]

theorem shadow_map (ha : 0 < a) (ok : shadowReady P s E w) :
    mapsOnto (fairRows n w) (shadowFrame E) (shadowLabel P s w) := by
  obtain ⟨start,rest⟩ := ok
  obtain ⟨inside,single,holes⟩ := (not_or.mp rest).imp_right not_or.mp
  have outer (x : Fin n) (q : ShadowTag m) (ok : shadowTarget P s q x) :
      ∃ y, fairRows n w x y ∧ shadowLabel P s w y = .inr q := by
    obtain ⟨y,out,e,miss⟩ := Classical.byContradiction (fun no => holes ⟨x,q,ok,no⟩)
    exact ⟨y,e,shadow_tag_of_miss single out miss⟩
  constructor
  · rintro (i|q)
    · exact ⟨_,shadow_core_iff.mpr (label_chosen P s (i,⟨0,ha⟩))⟩
    obtain ⟨y,_,tag⟩ := outer (P.reserve ⟨0,ha⟩) q (by simp [shadowTarget,label_reserve])
    exact ⟨y,tag⟩
  intro x target
  constructor
  · cases target with
    | inr q => rw [shadow_target_iff]; exact outer x q
    | inl j =>
      intro allow
      apply Classical.byContradiction
      intro no
      have miss : missesRow x (hitList P s (some j)) w :=
        fun y hy e => no ⟨y,e,shadow_core_iff.mpr (hit_label _ _ _ _ hy)⟩
      cases h : shadowLabel P s w x with
      | inl i =>
        rw [h] at allow
        obtain ⟨u,rfl⟩ := label_some P s (shadow_core_iff.mp h)
        exact inside ⟨(i,u),j,allow,miss⟩
      | inr q =>
        have line : absent (shadowLine P s (some (false,j)) x) w := by
          rintro ⟨z,y⟩ mem
          change ¬ fairRows n w z y
          have both : z = x ∧ y ∈ hitList P s (some j) := (shadow_line_mem P s).mp mem
          rw [both.1]
          exact miss y both.2
        rw [shadow_tag_of_miss single (shadow_outer h).1 line] at allow
        exact allow rfl
  rintro ⟨y,e,rfl⟩
  cases hx : shadowLabel P s w x with
  | inl i =>
    have xi := shadow_core_iff.mp hx
    cases hy : shadowLabel P s w y with
    | inl j =>
      intro bad
      exact start (x,y) ((shadow_edges_iff P s E x y).mpr ⟨i,j,xi,shadow_core_iff.mp hy,bad⟩) e
    | inr q =>
      rintro (rfl : q = some (true,i))
      exact (shadow_outer hy).2 (by simp) (x,y)
        ((shadow_line_mem P s).mpr ⟨rfl,(shadow_fibre_iff _ _).mp xi⟩) e
  | inr q =>
    cases hy : shadowLabel P s w y with
    | inr => trivial
    | inl j =>
      rintro (rfl : q = some (false,j))
      exact (shadow_outer hx).2 (by simp) (x,y)
        ((shadow_line_mem P s).mpr ⟨rfl,(shadow_fibre_iff _ _).mp (shadow_core_iff.mp hy)⟩) e

end RandomKripke
