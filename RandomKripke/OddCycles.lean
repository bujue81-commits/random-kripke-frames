import RandomKripke.CharacteristicSemantics

/-! Finite centred counterframes for bounded lists of axioms. The cycle
length is chosen without using any theorem about primes. -/

namespace RandomKripke
open Formula

def wheelHub (r : Nat) : Fin (r+1) := ⟨r,by omega⟩

def rim (r : Nat) (hr : 0 < r) (i : Nat) : Fin (r+1) :=
  ⟨i%r,by have := Nat.mod_lt i hr; omega⟩

def directedWheel (r : Nat) (x y : Fin (r+1)) :=
  x.val = r ∨ y.val = r ∨ y.val = (x.val+1)%r

theorem wheel_centre (r : Nat) : hasCentre (directedWheel r) :=
  ⟨wheelHub r,fun _ => ⟨Or.inr (Or.inl rfl),Or.inl rfl⟩⟩

theorem wheel_edges {r : Nat} (hr : 0 < r) (x y : Fin (r+1)) :
    directedWheel r x y ↔ x.val = r ∨ y.val = r ∨
      (x.val+1 < r ∧ y.val = x.val+1) ∨ (x.val+1 = r ∧ y.val = 0) := by
  unfold directedWheel
  by_cases h : x.val+1 < r
  · rw [Nat.mod_eq_of_lt h]; omega
  by_cases he : x.val+1 = r
  · rw [he,Nat.mod_self]; omega
  omega

/-- On the rim C is at 0, D occupies the odd positions, and A the
remaining positions. The hub sees A and C and belongs to none. -/
theorem odd_wheel_refutes (u : Bool) {r : Nat} (hr : 3 ≤ r) (odd : r%2 = 1) :
    ¬ valid (directedWheel r) (forkFormula u) := by
  have pos : 0 < r := by omega
  let R := directedWheel r
  let V := fun (_ : Nat) (x : Fin (r+1)) => x.val < r ∧ x.val%2 = 0 ∧ 0 < x.val
  have A (x) : holds R V forkA x ↔ x.val < r ∧ x.val%2 = 0 ∧ 0 < x.val := Iff.rfl
  have toA (x) : holds R V (dia forkA) x ↔ x.val%2 = 1 := by
    simp only [holds,A,R,wheel_edges pos]
    constructor
    · rintro ⟨y,e,h⟩
      omega
    · intro h
      by_cases he : x.val = r
      · exact ⟨⟨2,by omega⟩,Or.inl he,by simp; omega⟩
      · refine ⟨⟨x.val+1,by omega⟩,?_⟩
        dsimp
        omega
  have C (x) : holds R V forkC x ↔ x.val = 0 := by
    change (¬ holds R V forkA x) ∧ (¬ holds R V (dia forkA) x) ↔ _
    rw [A,toA]
    omega
  have toC (x) : holds R V (dia forkC) x ↔ x.val = r ∨ x.val+1 = r := by
    change (∃ y, R x y ∧ holds R V forkC y) ↔ _
    simp only [C,R,wheel_edges pos]
    constructor
    · rintro ⟨y,e,h⟩
      omega
    · intro h
      refine ⟨⟨0,by omega⟩,?_,rfl⟩
      dsimp
      omega
  have D (x) : holds R V forkD x ↔ x.val < r ∧ x.val%2 = 1 := by
    change (¬ holds R V forkA x) ∧ holds R V (dia forkA) x ∧
      (¬ holds R V (dia forkC) x) ↔ _
    rw [A,toA,toC]
    omega
  intro h
  apply h V (wheelHub r)
  apply (everywhere_iff R V _ u (fun _ => centre_two_steps (wheel_centre r)) _).mpr
  intro x
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hx,y,e,hy⟩
    rw [A] at hx hy
    have := (wheel_edges pos x y).mp e
    omega
  · rintro ⟨hx,y,e,hy⟩
    rw [C] at hx hy
    have := (wheel_edges pos x y).mp e
    omega
  · rintro ⟨hx,y,e,hy⟩
    rw [D] at hx hy
    have := (wheel_edges pos x y).mp e
    omega

/-- Twice M factorial. Every positive gap up to M divides this number. -/
def wheelSpan : Nat → Nat
  | 0 => 2
  | M+1 => (M+1) * wheelSpan M

theorem span_spec (M : Nat) :
    2 ≤ wheelSpan M ∧ wheelSpan M % 2 = 0 ∧
      ∀ d, 0 < d → d ≤ M → d ∣ wheelSpan M := by
  induction M with
  | zero => exact ⟨by decide,by decide,fun d hp hl => by omega⟩
  | succ M ih =>
    rw [wheelSpan]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [Nat.mul_mod,ih.2.1]
      simp
    · intro d pos le
      rcases Nat.eq_or_lt_of_le le with he | hl
      · rw [he]; exact Nat.dvd_mul_right _ _
      exact Nat.dvd_trans (ih.2.2 d pos (by omega)) (Nat.dvd_mul_left _ _)

/-- Equal labels propagate one step forward. A collision with gap d
propagates through the full span and hence backward by one position. -/
theorem constant_rim {n M : Nat} (hn : n ≤ M) (a : Nat → Fin n)
    (period : ∀ i, a (wheelSpan M+1+i) = a i)
    (step : ∀ i j, a i = a j → a (i+1) = a (j+1)) :
    ∀ i, a i = a 0 := by
  have shift (i j : Nat) (e : a i = a j) (b : Nat) : a (i+b) = a (j+b) := by
    induction b with
    | zero => exact e
    | succ b ih => exact step _ _ ih
  obtain ⟨i,j,lt,le,e⟩ := initial_collision a
  obtain ⟨pos,_,div⟩ := span_spec M
  have big : M < wheelSpan M+1 := by
    apply Classical.byContradiction
    intro h
    have := Nat.le_of_dvd (by omega : 0 < wheelSpan M) (div (wheelSpan M+1) (by omega) (by omega))
    omega
  let d := j-i
  have eq : i+d = j := by unfold d; omega
  have rep (k : Nat) : a i = a (i+d*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply ih.trans
      have hh := shift i j e (d*k)
      rw [Nat.mul_succ,show i+(d*k+d) = j+d*k by omega]
      exact hh
  obtain ⟨k,hk⟩ := div d (by omega) (by omega)
  have he := shift _ _ (rep k) (1+(wheelSpan M+1-i))
  rw [← hk,show i+(1+(wheelSpan M+1-i)) = wheelSpan M+1+1 by omega,
    show i+wheelSpan M+(1+(wheelSpan M+1-i)) = wheelSpan M+1+(wheelSpan M+1+0) by omega,
    period,period,period] at he
  intro x
  induction x with
  | zero => rfl
  | succ x ih => exact (step _ _ ih).trans he

theorem rim_row {r n : Nat} (hr : 0 < r) {S : Fin n → Fin n → Prop}
    {f : Fin (r+1) → Fin n} (hf : mapsOnto (directedWheel r) S f) (i : Nat) (v : Fin n) :
    S (f (rim r hr i)) v ↔ v = f (wheelHub r) ∨ v = f (rim r hr (i+1)) := by
  have row (y) : directedWheel r (rim r hr i) y ↔ y = wheelHub r ∨ y = rim r hr (i+1) := by
    have hi := Nat.mod_lt i hr
    simp only [directedWheel,rim,Fin.ext_iff,wheelHub,Nat.mod_add_mod,Nat.ne_of_lt hi,
      false_or]
  rw [hf.2]
  constructor
  · rintro ⟨y,e,rfl⟩
    exact Or.imp (congrArg f) (congrArg f) ((row y).mp e)
  · rintro (rfl | rfl)
    · exact ⟨_,(row _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨_,(row _).mpr (Or.inr rfl),rfl⟩

abbrev testWheel (M : Nat) := directedWheel (wheelSpan M+1)

theorem wheel_collapse {M n : Nat} (hn : n ≤ M) {S : Fin n → Fin n → Prop}
    {f : Fin (wheelSpan M+1+1) → Fin n} (hf : mapsOnto (testWheel M) S f) :
    (∀ x y, S x y) ∧ ∃ z v : Fin n, ∀ y, y = z ∨ y = v := by
  let r := wheelSpan M+1
  have hr : 0 < r := Nat.succ_pos _
  let z := f (wheelHub r)
  let a := fun i => f (rim r hr i)
  have row (i v) : S (a i) v ↔ v = z ∨ v = a (i+1) := rim_row hr hf i v
  have same : ∀ i, a i = a 0 := by
    apply constant_rim hn
    · intro i
      apply congrArg f
      apply Fin.ext
      exact Nat.add_mod_left r i
    · intro i j eq
      have hi := (row i _).mpr (Or.inr rfl)
      have hj := (row j _).mpr (Or.inr rfl)
      rw [eq] at hi
      rw [← eq] at hj
      rcases (row j _).mp hi with hx | hx
      · rcases (row i _).mp hj with hy | hy
        · exact hx.trans hy.symm
        · exact hy.symm
      exact hx
  have labels (y) : y = z ∨ y = a 0 := by
    obtain ⟨x,rfl⟩ := hf.1 y
    by_cases h : x.val = r
    · exact Or.inl (congrArg f (Fin.ext h))
    have e : x = rim r hr x.val := Fin.ext (Nat.mod_eq_of_lt (by change x.val < r; omega)).symm
    exact Or.inr ((congrArg f e).trans (same _))
  refine ⟨?_,z,a 0,labels⟩
  intro x y
  rcases labels x with rfl | rfl
  · obtain ⟨w,rfl⟩ := hf.1 y
    exact (hf.2 _ _).mpr ⟨w,Or.inl rfl,rfl⟩
  · rw [row,same 1]
    exact labels y

theorem test_wheel_refutes (u : Bool) (M : Nat) : ¬ valid (testWheel M) (forkFormula u) := by
  obtain ⟨h,e,_⟩ := span_spec M
  exact odd_wheel_refutes u (by omega) (by omega)

/-- Only finite centred sources are tested. The bound is per formula. -/
def boundedFiniteFailure (a : Formula) (d : Nat) :=
  ∀ (k : Nat) (R : Fin k → Fin k → Prop), hasCentre R → ¬ valid R a →
    ∃ n, n ≤ d ∧ ∃ (S : Fin n → Fin n → Prop) (f : Fin k → Fin n),
      mapsOnto R S f ∧ ¬ valid S a

def boundedExtras (a : Formula) := fairFormula a ∧ ∃ d, boundedFiniteFailure a d

theorem proposal_bounded {u : Bool} {a : Formula} (h : proposedExtras u a) :
    boundedExtras a := by
  rcases h with ⟨ha,m,S,hc,rfl⟩
  refine ⟨ha,m,?_⟩
  intro k R hR bad
  have hm : 0 < m := by obtain ⟨c,_⟩ := hc; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  obtain ⟨f,hf⟩ := (characteristic_iff u (fun _ => centre_two_steps hR) S hm).mp bad
  exact ⟨m,Nat.le_refl _,S,f,hf,characteristic_self u hc⟩

theorem wheel_valid {M d : Nat} {a : Formula} (ha : fairFormula a)
    (hw : boundedFiniteFailure a d) (le : d ≤ M) : valid (testWheel M) a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,hn,S,f,hf,hbad⟩ := hw _ _ (wheel_centre _) bad
  obtain ⟨all,z,v,hv⟩ := wheel_collapse (Nat.le_trans hn le) hf
  exact hbad (complete_pair_fair all z v hv ha)

theorem fork_unbounded (u : Bool) (d : Nat) : ¬ boundedFiniteFailure (forkFormula u) d :=
  fun hw => test_wheel_refutes u d (wheel_valid (fork_almost_sure u) hw (Nat.le_refl d))

theorem wheel_base {B : Nat → Nat → Prop} (ext : realizesExtensions B) (M : Nat)
    {a : Formula} (ha : valid B a) : valid (testWheel M) a := by
  obtain ⟨f,hf⟩ := (extension_image_iff ext (testWheel M)).mpr (wheel_centre _)
  exact image_valid hf ha

theorem wheel_eventually {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    {a : Formula} (ha : valid B a ∨ boundedExtras a) :
    ∃ d, ∀ M, d ≤ M → valid (testWheel M) a := by
  rcases ha with hb | ⟨hf,d,hw⟩
  · exact ⟨0,fun M _ => wheel_base ext M hb⟩
  exact ⟨d,fun _ => wheel_valid hf hw⟩

theorem eventual_wheel_list {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) (Γ : List Formula) (h : ∀ a ∈ Γ, ∃ d, ∀ M, d ≤ M → valid (testWheel M) a) :
    ∃ d, ∀ M, d ≤ M → (∀ a, valid B a ∨ a ∈ Γ → valid (testWheel M) a) ∧
      ¬ valid (testWheel M) (forkFormula u) := by
  induction Γ with
  | nil =>
    refine ⟨0,fun M _ => ⟨?_,test_wheel_refutes u M⟩⟩
    simpa using (fun a ha => wheel_base ext M (a := a) ha)
  | cons a l ih =>
    obtain ⟨d,hd⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨e,he⟩ := h a (by simp)
    refine ⟨max d e,fun M le => ⟨?_,test_wheel_refutes u M⟩⟩
    rintro b (hb | hb)
    · exact wheel_base ext M hb
    rcases List.mem_cons.mp hb with rfl | hl
    · exact he M (by omega)
    exact (hd M (by omega)).1 b (Or.inr hl)

/-- Eventual validity is closed under every proof rule, including the
unrestricted substitutions and universal necessitation. -/
theorem wheel_proof {P : Formula → Prop}
    (hyp : ∀ a, P a → ∃ d, ∀ M, d ≤ M → valid (testWheel M) a)
    {a : Formula} (ha : Derives P a) : ∃ d, ∀ M, d ≤ M → valid (testWheel M) a := by
  induction ha with
  | ax h => exact hyp _ h
  | mp _ _ ia ib =>
    obtain ⟨d,h⟩ := ia
    obtain ⟨e,g⟩ := ib
    refine ⟨max d e,fun M le v x => ?_⟩
    exact Classical.byContradiction (fun hn => g M (by omega) v x ⟨h M (by omega) v x,hn⟩)
  | sub σ _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d,fun M le v x => (substitution _ v σ _ x).mpr (h M le _ x)⟩
  | nec _ ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨d,fun M le v _ => ?_⟩
    rintro ⟨y,_,hn⟩
    exact hn (h M le v y)
  | globalNec _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d,fun M le v _ => h M le v⟩

theorem bounded_finite_gap {B : Nat → Nat → Prop} (ext : realizesExtensions B) (u : Bool) :
    ¬ Derives (fun b => valid B b ∨ boundedExtras b) (forkFormula u) := by
  intro proof
  obtain ⟨d,h⟩ := wheel_proof (fun _ => wheel_eventually ext) proof
  exact test_wheel_refutes u d (h d (Nat.le_refl _))

theorem finite_cycle_counterexample {B : Nat → Nat → Prop} (ext : realizesExtensions B)
    (u : Bool) :
    usesOnlyZero u (forkFormula u) ∧ fairFormula (forkFormula u) ∧
      ¬ Derives (fun b => valid B b ∨ proposedExtras u b) (forkFormula u) := by
  refine ⟨fork_one_letter u,fork_almost_sure u,?_⟩
  intro proof
  obtain ⟨d,h⟩ := wheel_proof (fun _ hp =>
    wheel_eventually ext (Or.imp_right proposal_bounded hp)) proof
  exact test_wheel_refutes u d (h d (Nat.le_refl _))

end RandomKripke
