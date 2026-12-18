import RandomKripke.ThreeLevels

/-! A depth lower bound for disjoint-variable separation, and an
interpolation obstruction which needs only failure probabilities. -/

namespace RandomKripke
open Formula

def lettersIn (S : Nat → Prop) : Formula → Prop
  | atom p => S p
  | neg a | dia a | globalBox a => lettersIn S a
  | conj a b => lettersIn S a ∧ lettersIn S b

def separateLetters (a b : Formula) :=
  ∃ S, lettersIn S a ∧ lettersIn (fun i => ¬ S i) b

variable {X Y : Type}

theorem agree_on_letters {S : Nat → Prop} {R : X → X → Prop}
    {V W : Nat → X → Prop} (agree : ∀ i, S i → ∀ x, V i x ↔ W i x)
    {a : Formula} (sub : lettersIn S a) (x : X) :
    holds R V a x ↔ holds R W a x := by
  induction a generalizing x with
  | atom i => exact agree i sub x
  | neg a ih => exact not_congr (ih sub x)
  | conj a b ia ib => exact and_congr (ia sub.1 x) (ib sub.2 x)
  | dia a ih => exact exists_congr (fun y => and_congr Iff.rfl (ih sub y))
  | globalBox a ih => exact forall_congr' (ih sub)

theorem shallow_centre_valid {R : X → X → Prop} (centre : hasCentre R)
    {a : Formula} (low : shallow 2 a) (fair : fairFormula a) : valid R a := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨_,_,T,⟨c,hc⟩,bad⟩ := filter_centre R centre fail
  apply bad
  intro V x
  exact (profile_truth hc V a 2 (by decide) low (.inl x) trivial).mp
    (profile_valid T fair _ _)

theorem centre_product_failure {R : X → X → Prop} {T : Y → Y → Prop}
    (cr : hasCentre R) (ct : hasCentre T) {a b : Formula}
    (sep : separateLetters a b) (ha : ¬ valid R a) (hb : ¬ valid T b) :
    ∃ D : X × Y → X × Y → Prop, hasCentre D ∧ ¬ valid D (levelOr a b) := by
  classical
  obtain ⟨c,hc⟩ := cr
  obtain ⟨d,hd⟩ := ct
  let D := fun x y : X × Y => R x.1 y.1 ∧ T x.2 y.2
  have pr : mapsOnto D R Prod.fst := by
    refine ⟨fun x => ⟨(x,d),rfl⟩,?_⟩
    intro x y
    constructor
    · exact fun h => ⟨(y,d),⟨h,(hd _).1⟩,rfl⟩
    · rintro ⟨z,h,rfl⟩
      exact h.1
  have pt : mapsOnto D T Prod.snd := by
    refine ⟨fun x => ⟨(c,x),rfl⟩,?_⟩
    intro x y
    constructor
    · exact fun h => ⟨(c,y),⟨(hc _).1,h⟩,rfl⟩
    · rintro ⟨z,h,rfl⟩
      exact h.2
  obtain ⟨V,bad⟩ := Classical.not_forall.mp ha
  obtain ⟨x,hx⟩ := Classical.not_forall.mp bad
  obtain ⟨W,bad⟩ := Classical.not_forall.mp hb
  obtain ⟨y,hy⟩ := Classical.not_forall.mp bad
  obtain ⟨S,sa,sb⟩ := sep
  let U := fun i (z : X × Y) => if S i then V i z.1 else W i z.2
  have left : holds D U a (x,y) ↔ holds R V a x := by
    refine Iff.trans (agree_on_letters ?_ sa _) (pullback pr V a _)
    intro i hi z
    simp [U,hi]
  have right : holds D U b (x,y) ↔ holds T W b y := by
    refine Iff.trans (agree_on_letters ?_ sb _) (pullback pt W b _)
    intro i hi z
    simp [U,hi]
  exact ⟨D,⟨(c,d),fun z => ⟨⟨(hc _).1,(hd _).1⟩,⟨(hc _).2,(hd _).2⟩⟩⟩,
    fun ok => ok U (x,y) ⟨fun h => hx (left.mp h),fun h => hy (right.mp h)⟩⟩

theorem shallow_hallden {a b : Formula} (sa : shallow 2 a) (sb : shallow 2 b)
    (sep : separateLetters a b) (h : fairFormula (levelOr a b)) :
    fairFormula a ∨ fairFormula b := by
  by_cases ha : fairFormula a
  · exact Or.inl ha
  right
  apply Classical.byContradiction
  intro hb
  obtain ⟨_,_,R,cr,bada⟩ := finite_centre_of_base_failure bit_frame_extensions
    (fun ok => ha (fair_base_validity bit_frame_extensions ok))
  obtain ⟨_,_,T,ct,badb⟩ := finite_centre_of_base_failure bit_frame_extensions
    (fun ok => hb (fair_base_validity bit_frame_extensions ok))
  obtain ⟨_,centre,bad⟩ := centre_product_failure cr ct sep bada badb
  exact bad (shallow_centre_valid centre ⟨sa,sb⟩ h)

theorem depth_two_hallden {a b : Formula} (ba : inFragment false a) (bb : inFragment false b)
    (da : localDepth a ≤ 2) (db : localDepth b ≤ 2)
    (sep : separateLetters a b) (h : fairFormula (levelOr a b)) :
    fairFormula a ∨ fairFormula b :=
  shallow_hallden (shallow_basic ba 2 da) (shallow_basic bb 2 db) sep h

def noZero (a : Formula) := lettersIn (fun i => i ≠ 0) a

theorem no_zero_truth {R : X → X → Prop} (V : Nat → X → Prop) (x : X)
    {a : Formula} (h : noZero a) :
    holds R (fun i y => i ≠ 0 ∧ V i y) a x ↔ holds R V a x :=
  agree_on_letters (fun _ hi _ => ⟨And.right,fun t => ⟨hi,t⟩⟩) h x

/-- No finite witness premise. The conclusion holds even for a bridge
with a universal modality of arbitrary nesting depth. -/
theorem rare_pair_interpolation {a b : Formula} (za : noZero a) (zb : noZero b)
    (apart : fairFormula (neg (conj a b)))
    (ha : ¬ fairFormula (neg a)) (hb : ¬ fairFormula (neg b)) :
    fairFormula (neg (conj (padZero a) (padZero b))) ∧
    ¬ ∃ i, usesOnlyZero true i ∧
      fairFormula (neg (conj (padZero a) (neg i))) ∧
      fairFormula (neg (conj i (padZero b))) := by
  constructor
  · apply fairTypical.mono (P := fun _ R => valid R (neg (conj a b)))
      (Q := fun _ R => valid R (neg (conj (padZero a) (padZero b)))) apart
    exact fun _ _ ok V x bad => ok V x ⟨bad.1.1,bad.2.1⟩
  rintro ⟨i,only,left,right⟩
  by_cases truth : atFalse i
  · apply hb
    apply fairTypical.mono (P := fun _ R => twoSteps R ∧ valid R (neg (conj i (padZero b))))
      (Q := fun _ R => valid R (neg b))
      (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun _ R => valid R (neg (conj i (padZero b)))) fair_two_steps right)
    rintro n R ⟨step,ok⟩ V x yes
    have ser : ∀ y, ∃ t, R y t := fun y => (step y y).imp fun _ h => h.1
    let W := fun j y => j ≠ 0 ∧ V j y
    have off : ∀ y, ¬ W 0 y := fun _ h => h.1 rfl
    exact ok W x ⟨(constant_at_zero ser off only x).mpr truth,
      (no_zero_truth V x zb).mpr yes,fun bad => bad.2 bad.1⟩
  · apply ha
    apply fairTypical.mono (P := fun _ R => twoSteps R ∧ valid R (neg (conj (padZero a) (neg i))))
      (Q := fun _ R => valid R (neg a))
      (fairTypical.meet (P := fun _ R => twoSteps R)
        (Q := fun _ R => valid R (neg (conj (padZero a) (neg i)))) fair_two_steps left)
    rintro n R ⟨step,ok⟩ V x yes
    have ser : ∀ y, ∃ t, R y t := fun y => (step y y).imp fun _ h => h.1
    let W := fun j y => j ≠ 0 ∧ V j y
    have off : ∀ y, ¬ W 0 y := fun _ h => h.1 rfl
    exact ok W x ⟨⟨(no_zero_truth V x za).mpr yes,fun bad => bad.2 bad.1⟩,
      fun h => truth ((constant_at_zero ser off only x).mp h)⟩

/-- After division by their common power of two, distinct odd phases
differ by at least one. The smaller coefficient is bounded by max a b. -/
theorem odd_phase_gap {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (ne : a ≠ b) (s t : Nat) :
    let x := a * 2^s
    let y := b * 2^t
    min x y + 2^(min s t) ≤ max x y ∧
      min x y ≤ max a b * 2^(min s t) := by
  have half (i j k : Nat) (hi : i % 2 = 1) (h : i ≠ j) :
      i+1 ≤ j*2^k ∨ j*2^k+1 ≤ i := by
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.mul_one]; omega
    | succ k =>
      rw [Nat.pow_succ,← Nat.mul_assoc]
      omega
  have one (i j u v : Nat) (hi : i % 2 = 1) (h : i ≠ j) (le : u ≤ v) :
      min (i*2^u) (j*2^v) + 2^u ≤ max (i*2^u) (j*2^v) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add,Nat.mul_comm (2^u),← Nat.mul_assoc]
    rcases half i j k hi h with h|h
    · have p := Nat.mul_le_mul_right (2^u) h
      rw [Nat.add_mul,Nat.one_mul] at p
      omega
    · have p := Nat.mul_le_mul_right (2^u) h
      rw [Nat.add_mul,Nat.one_mul] at p
      omega
  dsimp only
  rcases Nat.le_total s t with h|h
  · rw [Nat.min_eq_left h]
    exact ⟨one a b s t ha ne h, Nat.le_trans (Nat.min_le_left _ _)
      (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩
  · rw [Nat.min_eq_right h, Nat.min_comm (a * 2^s), Nat.max_comm (a * 2^s)]
    exact ⟨one b a t s hb (Ne.symm ne) h, Nat.le_trans (Nat.min_le_left _ _)
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

end RandomKripke
