import RandomKripke.ForkFormula

/-! A countable counterframe with no noncomplete finite image.
A collision on the infinite incoming ray propagates towards its fork. -/

namespace RandomKripke
open Formula

inductive ForkPoint where
  | hub | first | second | third | ray (i : Nat)
  deriving DecidableEq

open ForkPoint

def forkEdge : ForkPoint → ForkPoint → Prop
  | hub, _ => True
  | first, y => y = hub ∨ y = second
  | second, y => y = hub ∨ y = third
  | third, y => y = hub ∨ y = first
  | ray 0, y => y = hub ∨ y = first ∨ y = second
  | ray (i+1), y => y = hub ∨ y = ray i

theorem fork_centre (x : ForkPoint) : forkEdge x hub := by
  cases x with
  | ray i => cases i <;> exact Or.inl rfl
  | hub => trivial
  | _ => exact Or.inl rfl

theorem fork_two_steps : twoSteps forkEdge :=
  fun x _ => ⟨hub,fork_centre x,True.intro⟩

def forkRed : ForkPoint → Prop
  | third => True
  | ray n => n%2 = 0
  | _ => False

def forkVal (_ : Nat) := forkRed

theorem sees_red (x : ForkPoint) :
    holds forkEdge forkVal (dia forkA) x ↔ ¬ forkRed x ∧ x ≠ first := by
  change (∃ y, forkEdge x y ∧ forkRed y) ↔ _
  cases x with
  | hub => exact iff_of_true ⟨third,True.intro,True.intro⟩ (by simp [forkRed])
  | first | second | third => simp [forkEdge,forkRed,or_and_right,exists_or]
  | ray i =>
    cases i <;> simp [forkEdge,forkRed,or_and_right,exists_or]
    omega

theorem fork_C_exact (x : ForkPoint) :
    holds forkEdge forkVal forkC x ↔ x = first := by
  change (¬forkRed x) ∧ ¬holds forkEdge forkVal (dia forkA) x ↔ _
  rw [sees_red]
  by_cases hx : x = first
  · simp [hx,forkRed]
  · simp [hx]

theorem fork_D_exact (x : ForkPoint) :
    holds forkEdge forkVal forkD x ↔ x = second ∨ ∃ i, x = ray i ∧ i%2 = 1 := by
  change (¬forkRed x) ∧ holds forkEdge forkVal (dia forkA) x ∧
    ¬ (∃ y, forkEdge x y ∧ holds forkEdge forkVal forkC y) ↔ _
  simp only [sees_red,fork_C_exact,exists_eq_right]
  cases x with
  | ray i =>
    cases i <;> simp [forkEdge,forkRed]
  | _ => simp [forkEdge,forkRed]

theorem fork_constraint_holds (x : ForkPoint) : holds forkEdge forkVal forkConstraint x := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hx,ha⟩
    exact ((sees_red x).mp ha).1 hx
  · rintro ⟨hx,y,e,hy⟩
    rw [(fork_C_exact x).mp hx,(fork_C_exact y).mp hy] at e
    simp [forkEdge] at e
  · rintro ⟨hx,y,e,hy⟩
    rw [fork_D_exact] at hx hy
    rcases hx with rfl | ⟨i,rfl,hi⟩
    · rcases hy with rfl | ⟨j,rfl,_⟩ <;> simp [forkEdge] at e
    · cases i with
      | zero => contradiction
      | succ i =>
        rcases hy with rfl | ⟨j,rfl,hj⟩ <;> simp [forkEdge] at e
        omega

theorem fork_refutes (u : Bool) : ¬ valid forkEdge (forkFormula u) :=
  fun h => h forkVal hub
    ((everywhere_iff _ _ _ u (fun _ => fork_two_steps) _).mpr fork_constraint_holds)

def requestTime (p : Nat × Nat) := (p.1 + p.2)^2 + p.1

theorem requestTime_lt {p q : Nat × Nat} (h : p.1+p.2 < q.1+q.2) :
    requestTime p < requestTime q := by
  have hh := Nat.mul_le_mul h h
  unfold requestTime
  rw [Nat.pow_two,Nat.pow_two]
  change (p.1+p.2+1)*(p.1+p.2+1) ≤ _ at hh
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at hh
  omega

theorem requestTime_inj (p q : Nat × Nat) (e : requestTime p = requestTime q) : p = q := by
  have he : p.1+p.2 = q.1+q.2 := by
    rcases Nat.lt_trichotomy (p.1+p.2) (q.1+q.2) with hl | he | hg
    · exact False.elim (Nat.ne_of_lt (requestTime_lt hl) e)
    · exact he
    · exact False.elim (Nat.ne_of_lt (requestTime_lt hg) e.symm)
  unfold requestTime at e
  rw [he] at e
  apply Prod.ext <;> omega

open Classical in
noncomputable def requestAt (t : Nat) : Nat × Nat :=
  if h : ∃ p, requestTime p = t then Classical.choose h else (0,0)

theorem requestAt_time (p : Nat × Nat) : requestAt (requestTime p) = p := by
  have h : ∃ q, requestTime q = requestTime p := ⟨p,rfl⟩
  unfold requestAt
  rw [dite_eq_left h]
  exact requestTime_inj _ _ (Classical.choose_spec h)

theorem request_ready (t : Nat) : (requestAt t).1 ≤ t := by
  unfold requestAt
  split
  · rename_i h
    exact Nat.le_trans (Nat.le_add_left _ (( (Classical.choose h).1 + (Classical.choose h).2 )^2))
      (Nat.le_of_eq (Classical.choose_spec h))
  · exact Nat.zero_le _

theorem enumerated_centre_image {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {Y : Type} {R : Y → Y → Prop} (hc : hasCentre R)
    (e : Nat → Y) (onto : ∀ y, ∃ j, e j = y) : ∃ f, mapsOnto B R f := by
  obtain ⟨c,h⟩ := hc
  let D : ImageSchedule R := {
    centre := c
    send := fun y => (h y).2
    receive := fun y => (h y).1
    source := fun t => (requestAt t).1
    label := fun t => e (requestAt t).2
    ready := request_ready
    covers := by
      intro x y
      obtain ⟨j,rfl⟩ := onto y
      exact ⟨requestTime (x,j),by simp [requestAt_time]⟩ }
  exact ⟨_,scheduled_image (extension_isolated ext) D⟩

def forkEnum : Nat → ForkPoint
  | 0 => hub
  | 1 => first
  | 2 => second
  | 3 => third
  | i+4 => ray i

theorem fork_base_image {B : Nat → Nat → Prop} (ext : realizesExtensions B) :
    ∃ f, mapsOnto B forkEdge f := by
  apply enumerated_centre_image ext ⟨hub,fun x => ⟨fork_centre x,True.intro⟩⟩ forkEnum
  intro y
  cases y with
  | hub => exact ⟨0,rfl⟩
  | first => exact ⟨1,rfl⟩
  | second => exact ⟨2,rfl⟩
  | third => exact ⟨3,rfl⟩
  | ray i => exact ⟨i+4,by simp [forkEnum]⟩

theorem finite_collision {n : Nat} (f : Nat → Fin n) (k : Nat) :
    ∃ i j, k ≤ i ∧ i < j ∧ f i = f j := by
  obtain ⟨i,j,lt,_,eq⟩ := initial_collision (n := n) (fun i => f (k+i))
  exact ⟨k+i,k+j,by omega,by omega,eq⟩

section Images

variable {n : Nat} {S : Fin n → Fin n → Prop} {f : ForkPoint → Fin n}

theorem fork_forth (hf : mapsOnto forkEdge S f) {x y : ForkPoint} (h : forkEdge x y) :
    S (f x) (f y) := (hf.2 x _).mpr ⟨y,h,rfl⟩

theorem fork_row (hf : mapsOnto forkEdge S f) (x y : ForkPoint)
    (h : ∀ z, forkEdge x z ↔ z = hub ∨ z = y) (v : Fin n) :
    S (f x) v ↔ v = f hub ∨ v = f y := by
  rw [hf.2]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (h z).mp hz with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨hub,fork_centre _,rfl⟩
    · exact ⟨y,(h y).mpr (Or.inr rfl),rfl⟩

theorem ray_row (hf : mapsOnto forkEdge S f) (i : Nat) (v : Fin n) :
    S (f (ray (i+1))) v ↔ v = f hub ∨ v = f (ray i) :=
  fork_row hf _ _ (fun _ => Iff.rfl) v

theorem ray_cancel (hf : mapsOnto forkEdge S f) {i j : Nat}
    (h : f (ray (i+1)) = f (ray (j+1))) : f (ray i) = f (ray j) := by
  have a := (ray_row hf i _).mpr (Or.inr rfl)
  have b := (ray_row hf j _).mpr (Or.inr rfl)
  rw [h] at a
  rw [← h] at b
  rcases (ray_row hf j _).mp a with hi | hi
  · rcases (ray_row hf i _).mp b with hj | hj
    · exact hi.trans hj.symm
    · exact hj.symm
  · exact hi

theorem ray_repeats (hf : mapsOnto forkEdge S f) (k : Nat) :
    ∃ j > k, f (ray k) = f (ray j) := by
  obtain ⟨i,j,hk,hij,e⟩ := finite_collision (fun t => f (ray t)) k
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d generalizing j with
  | zero => exact ⟨j,hij,e⟩
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (ray_cancel hf e)

theorem short_fork_image (hf : mapsOnto forkEdge S f) :
    ∃ v, ∀ y, y = f hub ∨ y = v := by
  apply Classical.byContradiction
  intro big
  have send (v) : S (f hub) v := by
    obtain ⟨x,rfl⟩ := hf.1 v
    exact fork_forth hf True.intro
  have non (x y : ForkPoint) (row : ∀ z, forkEdge x z ↔ z = hub ∨ z = y) :
      f x ≠ f hub := by
    intro he
    exact big ⟨f y,fun v => (fork_row hf x y row v).mp (he.symm ▸ send v)⟩
  have n₁ := non first second (fun _ => Iff.rfl)
  have n₂ := non second third (fun _ => Iff.rfl)
  have n₃ := non third first (fun _ => Iff.rfl)
  have nr (i) : f (ray i) ≠ f hub := by
    obtain ⟨j,hj,he⟩ := ray_repeats hf i
    cases j with
    | zero => omega
    | succ j => rw [he]; exact non _ (ray j) (fun _ => Iff.rfl)
  have eq : f first = f second := by
    obtain ⟨j,hj,he⟩ := ray_repeats hf 0
    cases j with
    | zero => omega
    | succ j =>
      have h₁ : S (f (ray 0)) (f first) := fork_forth hf (Or.inr (Or.inl rfl))
      have h₂ : S (f (ray 0)) (f second) := fork_forth hf (Or.inr (Or.inr rfl))
      rw [he] at h₁ h₂
      exact (((ray_row hf j _).mp h₁).resolve_left n₁).trans
        (((ray_row hf j _).mp h₂).resolve_left n₂).symm
  have step := fork_row hf first second (fun _ => Iff.rfl)
  have eq₃ : f third = f second := by
    have he : S (f second) (f third) := fork_forth hf (Or.inr rfl)
    rw [← eq] at he
    exact ((step _).mp he).resolve_left n₃
  have down (k j : Nat) (le : k ≤ j) (he : f (ray j) = f first) :
      f (ray k) = f first := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction d with
    | zero => exact he
    | succ d ih =>
      have hr := (ray_row hf (k+d) _).mpr (Or.inr rfl)
      rw [← Nat.add_assoc] at he
      rw [he] at hr
      exact ih ((((step _).mp hr).resolve_left (nr _)).trans eq.symm)
  have rays (i : Nat) : f (ray i) = f first := by
    induction i with
    | zero =>
      obtain ⟨j,hj,he⟩ := ray_repeats hf 0
      cases j with
      | zero => omega
      | succ j =>
        have hr : S (f (ray 0)) (f first) := fork_forth hf (Or.inr (Or.inl rfl))
        rw [he] at hr
        exact down 0 j (by omega) (((ray_row hf j _).mp hr).resolve_left n₁).symm
    | succ i ih =>
      obtain ⟨j,hj,he⟩ := ray_repeats hf (i+1)
      cases j with
      | zero => omega
      | succ j => exact down (i+1) j (by omega) ((ray_cancel hf he).symm.trans ih)
  apply big
  refine ⟨f first,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hf.1 y
  cases x with
  | hub => exact Or.inl rfl
  | first => exact Or.inr rfl
  | second => exact Or.inr eq.symm
  | third => exact Or.inr (eq₃.trans eq.symm)
  | ray i => exact Or.inr (rays i)

theorem complete_fork_image (hf : mapsOnto forkEdge S f) : ∀ x y, S x y := by
  obtain ⟨v,hv⟩ := short_fork_image hf
  have hubAll (x) : S (f hub) x := by
    obtain ⟨y,rfl⟩ := hf.1 x
    exact fork_forth hf True.intro
  have allHub (x) : S x (f hub) := by
    obtain ⟨y,rfl⟩ := hf.1 x
    exact fork_forth hf (fork_centre y)
  have loop : S v v := by
    apply Classical.byContradiction
    intro no
    have ne : v ≠ f hub := fun he => no (he.symm ▸ hubAll (f hub))
    have flip (x y : ForkPoint) (row : ∀ z, forkEdge x z ↔ z = hub ∨ z = y) :
        f x = f hub ↔ ¬ f y = f hub := by
      constructor
      · intro he hy
        have h := hubAll v
        rw [← he] at h
        exact ne (((fork_row hf x y row v).mp h).resolve_left ne |>.trans hy)
      · intro h
        rcases hv (f x) with hx | hx
        · exact hx
        have hy := (hv (f y)).resolve_left h
        have edge := fork_forth hf ((row y).mpr (Or.inr rfl))
        rw [hx,hy] at edge
        contradiction
    have a := flip first second (fun _ => Iff.rfl)
    have b := flip second third (fun _ => Iff.rfl)
    have c := flip third first (fun _ => Iff.rfl)
    grind
  intro x y
  rcases hv x with rfl | rfl
  · exact hubAll _
  rcases hv y with rfl | rfl
  · exact allHub _
  · exact loop

/-- Every finite image is already an image of the complete two-point
frame. Its frequent occurrence was proved by the length-one repair. -/
theorem fork_image_fair (hf : mapsOnto forkEdge S f) {a : Formula} (ha : fairFormula a) :
    valid S a := by
  obtain ⟨v,hv⟩ := short_fork_image hf
  exact complete_pair_fair (complete_fork_image hf) _ v hv ha

end Images

end RandomKripke
