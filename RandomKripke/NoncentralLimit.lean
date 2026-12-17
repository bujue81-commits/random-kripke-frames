import RandomKripke.CountableImages

/-! An unconditional zero limit for all fixed noncentral target frames.
One event rules out all noncentral images of the same size simultaneously.
The source model is the uniform distribution on all ordered-pair bit strings. -/

namespace RandomKripke

def commonNeighbours {X : Type} (R : X → X → Prop) (m : Nat) :=
  ∀ l : List X, l.length = m → l.Nodup → ∃ z, ∀ x ∈ l, R x z ∧ R z x

def hasCentre {Y : Type} (R : Y → Y → Prop) := ∃ c, ∀ y, R y c ∧ R c y

/-- One representative of each fibre is enough. The common neighbour of
these representatives supplies its own loop after projection. -/
theorem common_forces_centre {X : Type} {R : X → X → Prop}
    {m : Nat} (hc : commonNeighbours R m)
    {S : Fin m → Fin m → Prop} {f : X → Fin m} (hf : mapsOnto R S f) :
    hasCentre S := by
  let g := fun i => Classical.choose (hf.1 i)
  have hg (i) : f (g i) = i := Classical.choose_spec (hf.1 i)
  have nd : ((List.finRange m).map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange m)
    intro i j hij he
    exact hij ((hg i).symm.trans ((congrArg f he).trans (hg j)))
  obtain ⟨z,hz⟩ := hc _ (by simp) nd
  refine ⟨f z, fun i => ?_⟩
  obtain ⟨a,b⟩ := hz (g i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have h₁ := (hf.2 (g i) (f z)).mpr ⟨z,a,rfl⟩
  rw [hg] at h₁
  exact ⟨h₁, (hf.2 z i).mpr ⟨g i,b,hg i⟩⟩

/-- A finite tuple of natural numbers fits inside some initial segment. -/
theorem list_bounded_nat (l : List Nat) : ∃ n, ∀ x ∈ l, x < n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (a+1), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hl
    · omega
    · have := h x hl
      omega

theorem extension_common {B : Nat → Nat → Prop} (h : realizesExtensions B) (m : Nat) :
    commonNeighbours B m := by
  intro l _ _
  obtain ⟨n,hn⟩ := list_bounded_nat l
  obtain ⟨z,_,_,hz⟩ := h n (fun _ => True) (fun _ => True) True
  refine ⟨z, ?_⟩
  intro x hx
  have he := hz x (hn x hx)
  exact ⟨he.1.mpr True.intro,he.2.mpr True.intro⟩

theorem extension_image_iff {B : Nat → Nat → Prop} (h : realizesExtensions B)
    {m : Nat} (R : Fin m → Fin m → Prop) :
    (∃ f, mapsOnto B R f) ↔ hasCentre R := by
  constructor
  · rintro ⟨f,hf⟩
    exact common_forces_centre (extension_common h m) hf
  · rintro ⟨c,hc⟩
    let D : CentralTable R :=
      { centre := c
        send := fun i => (hc i).2
        receive := fun i => (hc i).1
        size := m
        positive := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
        label := fun i => if h : i < m then ⟨i,h⟩ else c
        covers := fun i => ⟨i.val,i.isLt,by simp [i.isLt]⟩ }
    exact ⟨_,central_table_image (extension_isolated h) D⟩

section Neighbours
variable {n : Nat}

def linked (l : List (Fin n)) (z : Fin n) (a : FairWord n) :=
  ∀ x ∈ l, fairRows n a x z ∧ fairRows n a z x

def someLinked (l s : List (Fin n)) (a : FairWord n) :=
  ∃ z ∈ s, linked l z a

theorem linked_invariant {u v z : Fin n} {l : List (Fin n)}
    (h : ∀ x ∈ l, (u ≠ x ∨ v ≠ z) ∧ (u ≠ z ∨ v ≠ x)) (a : FairWord n) :
    linked l z (flipEdge u v a) ↔ linked l z a := by
  unfold linked
  apply forall_congr'
  intro x
  by_cases hx : x ∈ l
  · rw [flip_edge_other a (h x hx).1, flip_edge_other a (h x hx).2]
  · simp [hx]

/-- If earlier tests p use no coordinates between z and the list, requiring
all the two-way edges at z keeps exactly 1 / 4^length of the failures. -/
theorem linked_fraction (l : List (Fin n)) (z : Fin n) (nd : l.Nodup) (hz : z ∉ l)
    (p : FairWord n → Prop)
    (keep : ∀ x ∈ l, ∀ a, (p (flipEdge x z a) ↔ p a) ∧ (p (flipEdge z x a) ↔ p a)) :
    4^l.length * badCount (fun a => p a ∨ ¬ linked l z a) (List.finRange (2^(n*n))) =
    badCount p (List.finRange (2^(n*n))) := by
  induction l with
  | nil =>
    have he : (fun a => p a ∨ ¬ linked [] z a) = p := by
      funext a
      simp [linked]
    rw [he]
    simp
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons, not_or] at hz
    have hi := ih hn hz.2 (fun y hy => keep y (List.mem_cons_of_mem _ hy))
    let q := fun a => p a ∨ ¬ linked l z a
    have keepX := keep x (by simp)
    have keep₁ : ∀ a, q (flipEdge x z a) ↔ q a := by
      intro a
      refine or_congr (keepX a).1 (not_congr (linked_invariant ?_ a))
      intro y hy
      exact ⟨Or.inl (fun e => hx (e.symm ▸ hy)), Or.inl (Ne.symm hz.1)⟩
    have keep₂ : ∀ a, q (flipEdge z x a) ↔ q a := by
      intro a
      refine or_congr (keepX a).2 (not_congr (linked_invariant ?_ a))
      intro y hy
      exact ⟨Or.inr (Ne.symm hz.1), Or.inr (fun e => hx (e.symm ▸ hy))⟩
    have hq := fair_quarter x x z q (Ne.symm hz.1) keep₁ keep₂
    have he : (fun a => p a ∨ ¬ linked (x :: l) z a) =
        (fun a => q a ∨ ¬ (fairRows n a x z ∧ fairRows n a z x)) := by
      funext a
      apply propext
      simp only [linked, List.forall_mem_cons, q]
      simp only [Classical.not_and_iff_not_or_not, or_assoc, or_left_comm, or_comm]
    rw [he, List.length_cons, Nat.pow_succ, Nat.mul_assoc, hq]
    exact hi

theorem some_linked_invariant {l s : List (Fin n)} {u v : Fin n}
    (hs : u ∉ s ∧ v ∉ s) (a : FairWord n) :
    someLinked l s (flipEdge u v a) ↔ someLinked l s a := by
  unfold someLinked
  apply exists_congr
  intro w
  by_cases hw : w ∈ s
  · have hu : u ≠ w := fun he => hs.1 (he.symm ▸ hw)
    have hv : v ≠ w := fun he => hs.2 (he.symm ▸ hw)
    exact and_congr Iff.rfl
      (linked_invariant (fun _ _ => ⟨Or.inr hv,Or.inl hu⟩) a)
  · simp [hw]

theorem some_linked_step (l s : List (Fin n)) (z : Fin n)
    (hl : l.Nodup) (hz : z ∉ l) (hs : z ∉ s) (dis : ∀ x ∈ l, x ∉ s) :
    4^l.length * badCount (someLinked l (z :: s)) (List.finRange (2^(n*n))) =
    (4^l.length-1) * badCount (someLinked l s) (List.finRange (2^(n*n))) := by
  have hf := linked_fraction l z hl hz (someLinked l s) (fun x hx a =>
    ⟨some_linked_invariant ⟨dis x hx,hs⟩ a,some_linked_invariant ⟨hs,dis x hx⟩ a⟩)
  have add := bad_count_split (someLinked l s) (linked l z) (List.finRange (2^(n*n)))
  have he : someLinked l (z :: s) = fun a => someLinked l s a ∨ linked l z a := by
    funext a
    apply propext
    simp [someLinked, or_comm]
  rw [he]
  have calcStep (d a b c : Nat) (hd : d > 0) (h : d*c = a) (he : b+c = a) :
      d*b = (d-1)*a := by
    have ht : d*(b+c) = d*a := congrArg _ he
    rw [Nat.mul_add,h] at ht
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  exact calcStep _ _ _ _ (Nat.pow_pos (by decide)) hf add

theorem some_linked_count (l s : List (Fin n)) (hl : l.Nodup) (hs : s.Nodup)
    (dis : ∀ x ∈ l, x ∉ s) :
    (4^l.length)^s.length * badCount (someLinked l s) (List.finRange (2^(n*n))) =
    (4^l.length-1)^s.length * 2^(n*n) := by
  induction s with
  | nil =>
    have h := bad_count_full (someLinked l []) (by simp [someLinked]) (List.finRange (2^(n*n)))
    rw [h,List.length_finRange,List.length_nil,Nat.pow_zero,Nat.pow_zero]
  | cons z s ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hs
    have hzl : z ∉ l := fun h => dis z h (by simp)
    have dl := fun x hx h => dis x hx (List.mem_cons_of_mem z h)
    have hi := ih hn dl
    rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, some_linked_step l s z hl hzl hz dl,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm ((4^l.length)^s.length) (4^l.length-1),
      Nat.mul_assoc, hi]
    ac_rfl

theorem complement_list (l : List (Fin n)) (hl : l.Nodup) :
    ∃ s : List (Fin n), s.Nodup ∧ s.length = n-l.length ∧ ∀ x, x ∈ s ↔ x ∉ l := by
  induction l with
  | nil => exact ⟨List.finRange n, List.nodup_finRange n, by simp,
      fun x => by simp [List.mem_finRange]⟩
  | cons z l ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨s,hs,len,mem⟩ := ih hn
    refine ⟨s.erase z, hs.erase _, ?_, ?_⟩
    · rw [List.length_erase_of_mem ((mem z).mpr hz),len,List.length_cons]
      omega
    · intro x
      rw [hs.mem_erase_iff, mem, List.mem_cons]
      simp

theorem bad_count_lists {α : Type} (m : Nat) (P : List (Fin n) → α → Prop)
    (l : List α) (d b : Nat)
    (h : ∀ s, s.length = m → d * badCount (P s) l ≤ b) :
    d * badCount (fun a => ∀ s, s.length = m → P s a) l ≤ n^m * b := by
  induction m generalizing P with
  | zero =>
    have ht := h [] rfl
    rw [Nat.pow_zero, Nat.one_mul]
    apply Nat.le_trans _ ht
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro a ha s hs
    rw [List.length_eq_zero_iff.mp hs]
    exact ha
  | succ k ih =>
    let f := fun (i : Fin n) a => ∀ s : List (Fin n), s.length = k → P (i::s) a
    have hi (i) : d * badCount (f i) l ≤ n^k * b :=
      ih (fun s => P (i::s)) (fun s hs => h (i::s) (by simp [hs]))
    have ht := bad_count_universal f l (List.finRange n) d (n^k*b) hi
    rw [List.length_finRange] at ht
    rw [Nat.pow_succ, Nat.mul_comm (n^k) n, Nat.mul_assoc]
    apply Nat.le_trans _ ht
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro a ha s hs
    cases s with
    | nil => simp at hs
    | cons i s => exact ha i (List.mem_finRange i) s (by simpa using hs)

theorem common_count (n m : Nat) :
    (4^m)^(n-m) * fairFailures (fun _ R => commonNeighbours R m) n ≤
      n^m * ((4^m-1)^(n-m) * 2^(n*n)) := by
  let P := fun (l : List (Fin n)) (a : FairWord n) => l.Nodup → ∃ z, linked l z a
  apply bad_count_lists (n := n) m P (List.finRange (2^(n*n)))
  intro l len
  by_cases hl : l.Nodup
  · obtain ⟨s,hs,ls,mem⟩ := complement_list l hl
    have hc := some_linked_count l s hl hs (fun x hx h => (mem x).mp h hx)
    rw [ls,len] at hc
    apply Nat.le_trans _ (Nat.le_of_eq hc)
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    rintro a ⟨z, _, h⟩ _
    exact ⟨z,h⟩
  · have ht : ∀ w : List (FairWord n), badCount (P l) w = 0 := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih =>
        have p : P l a := fun h => False.elim (hl h)
        rw [badCount,ih]
        simp [p]
    rw [ht, Nat.mul_zero]
    exact Nat.zero_le _

end Neighbours

/-- Integer version of exponential decay beating a linear factor. -/
theorem geometric_linear (r t : Nat) :
    (t+1)*r^t ≤ (r+1)*(r+1)^t := by
  have hl (s : Nat) : s*r^s ≤ r*(r+1)^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hp := Nat.pow_le_pow_left (Nat.le_succ r) s
      calc
        _ = (s*r^s + r^s)*r := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.succ_mul]
        _ ≤ (r*(r+1)^s + (r+1)^s)*r :=
          Nat.mul_le_mul_right _ (Nat.add_le_add ih hp)
        _ = r*(r+1)^(s+1) := by
          rw [← Nat.succ_mul, Nat.pow_succ]
          ac_rfl
  rw [Nat.succ_mul, Nat.succ_mul r]
  exact Nat.add_le_add (hl t) (Nat.pow_le_pow_left (Nat.le_succ r) t)

/-- Split an exponent into k equal blocks and a remainder. This avoids
any appeal to a real-valued limit theorem. -/
theorem geometric_polynomial (r t m k : Nat) (hk : 0 < k) :
    (t+m)^k * r^t ≤ ((k+m)*(r+1))^k * (r+1)^t := by
  let q := t / k
  let u := t % k
  have he : q*k + u = t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t k
  have hm : t+m ≤ (k+m)*(q+1) := by
    have hu : u < k := Nat.mod_lt _ hk
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm k q, Nat.mul_one]
    omega
  have hp : (t+m)*r^q ≤ ((k+m)*(r+1))*(r+1)^q := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hm)
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (geometric_linear r q)
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hp k)
    (Nat.pow_le_pow_left (Nat.le_succ r) u)
  rw [Nat.mul_pow (t+m), Nat.mul_pow ((k+m)*(r+1)),
     Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul,
     ← Nat.pow_add, ← Nat.pow_add, he] at hh
  exact hh

def neighbourConstant (m : Nat) := ((m+1+m)*4^m)^(m+1)

theorem common_rate (n m : Nat) (hn : m ≤ n) :
    n * fairFailures (fun _ R => commonNeighbours R m) n ≤
      neighbourConstant m * 2^(n*n) := by
  have h := geometric_polynomial (4^m-1) (n-m) m (m+1) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (Nat.pow_pos (a := 4) (n := m) (by decide))] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 4^m) (n := n-m) (Nat.pow_pos (by decide)))
  calc
    _ = n * ((4^m)^(n-m) * fairFailures (fun _ R => commonNeighbours R m) n) := by ac_rfl
    _ ≤ n * (n^m * ((4^m-1)^(n-m) * 2^(n*n))) :=
      Nat.mul_le_mul_left _ (common_count n m)
    _ = (n^(m+1) * (4^m-1)^(n-m)) * 2^(n*n) := by rw [Nat.pow_succ n m]; ac_rfl
    _ ≤ (neighbourConstant m * (4^m)^(n-m)) * 2^(n*n) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem fair_common_neighbours (m : Nat) :
    fairLimit (fun _ R => commonNeighbours R m) := by
  intro k _
  refine ⟨k * neighbourConstant m + m + 1, ?_⟩
  intro n hn
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = k * (n * fairFailures (fun _ R => commonNeighbours R m) n) := by ac_rfl
    _ ≤ k * (neighbourConstant m * 2^(n*n)) :=
      Nat.mul_le_mul_left _ (common_rate n m (by omega))
    _ = k * neighbourConstant m * 2^(n*n) := by rw [Nat.mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

/-- One event for every relation of order m. No union bound on the number
of target relations is necessary. -/
theorem fair_all_images_central (m : Nat) :
    fairLimit (fun _ R => ∀ S : Fin m → Fin m → Prop,
      (∃ f, mapsOnto R S f) → hasCentre S) := by
  apply fairTypical.mono (P := fun _ R => commonNeighbours R m)
    (Q := fun _ R => ∀ S : Fin m → Fin m → Prop,
      (∃ f, mapsOnto R S f) → hasCentre S) (fair_common_neighbours m)
  rintro n R h S ⟨f,hf⟩
  exact common_forces_centre h hf

theorem fair_noncentral_zero {m : Nat} (S : Fin m → Fin m → Prop) (h : ¬ hasCentre S) :
    fairLimit (fun _ R => ¬ ∃ f, mapsOnto R S f) := by
  apply fairTypical.mono (P := fun _ R => commonNeighbours R m)
    (Q := fun _ R => ¬ ∃ f, mapsOnto R S f) (fair_common_neighbours m)
  rintro n R hc ⟨f,hf⟩
  exact h (common_forces_centre hc hf)

end RandomKripke
