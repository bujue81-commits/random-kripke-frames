import RandomKripke.LogTransfer

/-! For a fixed old frame we can choose the projection with all new
fibres larger than any prescribed fixed multiple of log n. -/
namespace RandomKripke
open Formula

variable {n m t d : Nat} {R : Fin n → Fin n → Prop}

/-- No list of t exceptions covers all realizations of a prescribed type
over m points. The list includes the m parameters themselves. -/
def spareProfiles (R : Fin n → Fin n → Prop) (m t : Nat) :=
  ∀ a : VertexSet n, a.length = m → ∀ b : VertexSet n, b.length = t →
    a.Nodup → b.Nodup → a ⊆ b → ∀ i o, ∃ z, z ∉ b ∧ profileOn R a i o False z

theorem spare_count (n m t : Nat) :
    (profileCount m)^(n-t) * fairFailures (fun _ R => spareProfiles R m t) n ≤
      n^(m+t) * (2^m*(2^m*((profileCount m-1)^(n-t)*wordCount n))) := by
  rw [Nat.pow_add n,Nat.mul_assoc (n^m)]
  unfold fairFailures spareProfiles
  apply bad_count_lists
  intro a la
  apply bad_count_lists
  intro b lb
  by_cases ok : a.Nodup ∧ b.Nodup ∧ a ⊆ b
  · obtain ⟨ha,hb,sub⟩ := ok
    obtain ⟨s,hs,ls,mem⟩ := complement_list b hb
    let full := List.finRange (wordCount n)
    let D := (profileCount m)^(n-t)
    let B := (profileCount m-1)^(n-t)*wordCount n
    let F := fun i w => ∀ o ∈ bitChoices a, profileFound a s i o False w
    have hi (i) : D * badCount (F i) full ≤ 2^m * B := by
      rw [← la,← bit_choices_length]
      apply bad_count_universal
      intro o
      have eq := no_profile_count a s i o False ha hs
        (fun x hx e => (mem _).mp hx (sub e))
      rw [ls,lb,la] at eq
      exact Nat.le_of_eq eq
    have h := bad_count_universal F full (bitChoices a) D _ hi
    rw [bit_choices_length,la] at h
    apply Nat.le_trans _ h
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro w all _ _ _ i o
    obtain ⟨i',mi,ei⟩ := bit_choices_cover a i
    obtain ⟨o',mo,eo⟩ := bit_choices_cover a o
    obtain ⟨z,hz,loop,e⟩ := all i' mi o' mo
    exact ⟨z,(mem z).mp hz,loop,fun x hx =>
      ⟨(e x hx).1.trans (ei x hx),(e x hx).2.trans (eo x hx)⟩⟩
  · have zero := event_none (n := n) (p := fun w =>
        ¬ (a.Nodup → b.Nodup → a ⊆ b → ∀ i o,
          ∃ z, z ∉ b ∧ profileOn (fairRows n w) a i o False z))
        (fun _ h => h (fun ha hb sub => False.elim (ok ⟨ha,hb,sub⟩)))
    simp only [eventCount,Classical.not_not] at zero
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _

theorem spare_rate {l : Nat} (hi : n ≤ 2^(l+1))
    (room : profileCount m*((l+1)*(m+t)+m+m+l) ≤ n-t) :
    2^l * fairFailures (fun _ R => spareProfiles R m t) n ≤ wordCount n := by
  let D := profileCount m
  let r := n-t
  have h := fair_blocks D ((l+1)*(m+t)+m+m+l) r (Nat.two_pow_pos _) room
  have a := Nat.pow_le_pow_left hi (m+t)
  rw [← Nat.pow_mul] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) (show 0 < D from Nat.two_pow_pos _))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (spare_count n m t))
  calc
    _ = (n^(m+t)*2^m*2^m*2^l*(D-1)^r)*wordCount n := by unfold D r; ac_rfl
    _ ≤ (2^((l+1)*(m+t))*2^m*2^m*2^l*(D-1)^r)*wordCount n := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_right _ a
    _ ≤ _ := by rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]; exact Nat.mul_le_mul_right _ h

theorem spare_room {l : Nat} (hm : m ≤ l) (pos : 0 < l)
    (space : m+m+1+3+3*(l.log2+1) ≤ l) :
    profileCount m*((l+1)*(m+l*l)+m+m+l)+l*l ≤ 2^l := by
  have lin := Nat.mul_le_mul_left l (show 1 ≤ l by omega)
  rw [Nat.mul_one] at lin
  have sq := Nat.mul_le_mul_right (l*l) (show 1 ≤ l by omega)
  rw [Nat.one_mul] at sq
  have main := Nat.mul_le_mul (show l+1 ≤ 2*l by omega) (show m+l*l ≤ 2*(l*l) by omega)
  rw [show 2*l*(2*(l*l)) = 4*(l*(l*l)) by rw [show 4 = 2*2 by decide]; ac_rfl] at main
  have b := Nat.le_of_lt (Nat.lt_log2_self (n := l))
  have cube := Nat.mul_le_mul b (Nat.mul_le_mul b b)
  rw [← Nat.pow_add,← Nat.pow_add,show l.log2+1+(l.log2+1+(l.log2+1)) =
    3*(l.log2+1) by omega] at cube
  have lim : (l+1)*(m+l*l)+m+m+l+l*l ≤ 2^(3+3*(l.log2+1)) := by
    rw [Nat.pow_add 2 3]
    omega
  have h := Nat.mul_le_mul_left (profileCount m) lim
  rw [Nat.mul_add,profileCount,← Nat.pow_add,← Nat.add_assoc] at h
  have pad := Nat.mul_le_mul_right (l*l) (show 1 ≤ 2^(m+m+1) from Nat.two_pow_pos _)
  rw [Nat.one_mul] at pad
  exact Nat.le_trans (by unfold profileCount; omega)
    (Nat.pow_le_pow_right (by decide) space)

def spareRegular (m d : Nat) : LabelledEvent :=
  fun n R => m+2*d ≤ fanWidth d n ∧
    m+(fanWidth d n + d*blockWidth n) ≤ n.log2*n.log2 ∧
    n.log2*n.log2 ≤ n ∧ spareProfiles R m (n.log2*n.log2)

theorem fair_spare_regular (m d : Nat) : fairLimit (spareRegular m d) := by
  intro k _
  refine ⟨2^(2^(20+5*d+3*m+k)),?_⟩
  intro n hn
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have lo := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have lpos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo
  have ht := (Nat.le_log2 (by omega : n.log2 ≠ 0)).mpr lo
  let l := n.log2
  let j := l.log2
  have hs : j*j ≤ l := Nat.le_trans (square_le_power j (by unfold j l; omega))
    ((Nat.le_log2 (by omega : n.log2 ≠ 0)).mp (Nat.le_refl _))
  have hp := Nat.mul_le_mul_right j (show 6 ≤ j by unfold j l; omega)
  have ll := (Nat.le_log2 (by omega : n ≠ 0)).mp (Nat.le_refl _)
  have big : 6*j ≤ l := Nat.le_trans hp hs
  have lower : m+2*d ≤ fanWidth d n := by unfold fanWidth; unfold j l at *; omega
  have enough : m+(fanWidth d n + d*blockWidth n) ≤ l*l := by
    have h := Nat.mul_le_mul_right l (show 5*d+2 ≤ l by unfold j l at *; omega)
    have b := Nat.mul_le_mul_left d (show blockWidth n ≤ 5*l by unfold blockWidth l; omega)
    rw [Nat.add_mul,Nat.mul_assoc] at h
    rw [Nat.mul_left_comm] at b
    unfold fanWidth
    unfold j l at *
    omega
  have sp := Nat.le_trans (spare_room (m := m) (by unfold j l at *; omega)
    lpos (by unfold j l at *; omega)) ll
  have rate := spare_rate (m := m) (t := l*l)
    (Nat.le_of_lt (Nat.lt_log2_self (n := n))) (by unfold l at *; omega)
  have mono : fairFailures (spareRegular m d) n ≤
      fairFailures (fun _ R => spareProfiles R m (l*l)) n := by
    apply bad_count_mono
    exact fun _ h => ⟨lower,enough,by omega,h⟩
  have strict : k < 2^n.log2 := by
    have := Nat.lt_two_pow_self (n := n.log2)
    unfold j l at *
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2^n.log2)
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right strict
    (show 0 < wordCount n from Nat.two_pow_pos _))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left k (Nat.le_trans (Nat.mul_le_mul_left _ mono) rate)

theorem boundary_outside {e : Fin m → Fin n} (inj : ∀ i j, e i = e j → i = j)
    (spare : spareProfiles R m t) (room : t ≤ n) (q : Boundary m)
    (l : VertexSet n) (le : m+l.length ≤ t) :
    ∃ z, z ∉ l ∧ (¬ ∃ i, e i = z) ∧ boundaryOf R e z = q := by
  let a := (List.finRange m).map e
  have len : a.length = m := by simp [a]
  have nd := mapped_nodup _ (List.nodup_finRange m) e inj
  have mem (i) : e i ∈ a := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  obtain ⟨b,lb,nb,sub⟩ := pad_vertices (a++l) (m := t)
    (by rw [List.length_append,len]; exact le) room
  have inside : a ⊆ b := fun _ h => sub (List.mem_append_left _ h)
  let lift := fun (p : Fin m → Prop) x => ∃ i, e i = x ∧ p i
  have eq (p i) : lift p (e i) ↔ p i := by
    constructor
    · rintro ⟨j,h,hj⟩
      exact inj j i h ▸ hj
    exact fun h => ⟨i,rfl,h⟩
  obtain ⟨z,hz,_,ok⟩ := spare a len b lb nd nb inside (lift q.1) (lift q.2)
  refine ⟨z,fun h => hz (sub (List.mem_append_right _ h)),?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact hz (inside (mem i))
  exact Prod.ext (funext fun i => propext (((ok _ (mem i)).1).trans (eq _ _)))
    (funext fun i => propext (((ok _ (mem i)).2).trans (eq _ _)))

/-- The entire union of tests that stay small is supported on the old points.
This holds for every assignment of tests on the same profile frame. -/
theorem bounded_old_union {e : Fin m → Fin n} (inj : ∀ i j, e i = e j → i = j)
    {f : Fin n → ProfilePoint m}
    (fresh : ∀ y, (¬ ∃ i, e i = y) → f y = .inr (boundaryOf R e y))
    (reg : spareRegular m d n R)
    (P : Fin d → Fin n → Prop) (Q : Fin d → ProfilePoint m → Prop)
    (eq : ∀ i x, P i x ↔ Q i (f x)) :
    (pointsOf (outsideLarge P (largeTest P))).length ≤ m := by
  obtain ⟨_,pad,room,spare⟩ := reg
  have len : ((List.finRange m).map e).length = m := by simp
  apply Nat.le_trans _ (Nat.le_of_eq len)
  apply points_cover
  rintro x ⟨i,hx,small⟩
  by_cases h : ∃ j, e j = x
  · obtain ⟨j,rfl⟩ := h
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have sz := Nat.le_of_not_lt small
  obtain ⟨z,out,hz,same⟩ := boundary_outside inj spare room (boundaryOf R e x)
    (pointsOf (P i)) (Nat.le_trans (Nat.add_le_add_left sz _) pad)
  have he : f z = f x := by rw [fresh _ hz,fresh _ h,same]
  have hit := (eq _ _).mp hx
  rw [← he] at hit
  exact False.elim (out (points_mem.mpr ((eq _ _).mpr hit)))

def boundedFailure (T : Fin d → Formula) (a : Formula) (m : Nat) : LabelledEvent :=
  fun _ R => ∃ V z, ¬ holds R V a z ∧
    let P := fun j => holds R V (T j)
    (pointsOf (outsideLarge P (largeTest P))).length ≤ m ∧ ¬ logMass P

theorem bounded_failure_of_profile {a : Formula} (T : Fin d → Formula)
    {S : Fin m → Fin m → Prop} (bad : ¬ valid (profileFrame S) a) :
    fairLimit (boundedFailure T a m) := by
  obtain ⟨V,fail⟩ := Classical.not_forall.mp bad
  obtain ⟨y,hy⟩ := Classical.not_forall.mp fail
  apply fairTypical.mono (P := fun n R => spareRegular m d n R ∧ extendsUpTo R (m+1))
    (Q := boundedFailure T a m)
    (fairTypical.meet (P := spareRegular m d) (Q := fun _ R => extendsUpTo R (m+1))
      (fair_spare_regular m d) (fair_signed_extensions _))
  rintro n R ⟨reg,ext⟩
  obtain ⟨e,f,inj,fresh,onto⟩ := profile_image_with_fibres ext S
  obtain ⟨z,rfl⟩ := onto.1 y
  let U := fun p x => V p (f x)
  have bound := bounded_old_union inj fresh reg (fun j => holds R U (T j))
    (fun j => holds (profileFrame S) V (T j)) (fun _ _ => pullback onto _ _ _)
  refine ⟨U,z,fun h => hy ((pullback onto _ _ _).mp h),bound,?_⟩
  unfold logMass
  have := reg.1
  omega

theorem light_of_profile {a : Formula} (T : Fin d → Formula)
    (h : profileRefutes a) : fairLimit (lightFailure T a) := by
  obtain ⟨_,_,_,bad⟩ := h
  apply fairTypical.mono (Q := lightFailure T a) (bounded_failure_of_profile T bad)
  rintro n R ⟨V,z,no,_,small⟩
  exact ⟨V,z,no,small⟩

/-- The existence of a failure below the logarithmic threshold has a
zero-one law. The positive case is a bounded finite search. -/
theorem light_failure_iff {a : Formula} {T : Fin d → Formula} (ops : operandsOf T a) :
    (¬ fairLimit (fun n R => ¬ lightFailure T a n R)) ↔ profileRefutes a :=
  ⟨profile_of_recurrent_light ops,fun h zero => by
    obtain ⟨_,_,yes,no⟩ := fairTypical.possible
      (P := fun n R => lightFailure T a n R ∧ ¬ lightFailure T a n R)
      (fairTypical.meet (P := lightFailure T a) (Q := fun n R => ¬ lightFailure T a n R)
        (light_of_profile T h) zero)
    exact no yes⟩

theorem light_zero_one {a : Formula} {T : Fin d → Formula} (ops : operandsOf T a) :
    fairLimit (fun n R => ¬ lightFailure T a n R) ∨
      (profileRefutes a ∧ fairLimit (lightFailure T a) ∧
        fairLimit (stableFailure a (profileBound a))) := by
  by_cases no : fairLimit (fun n R => ¬ lightFailure T a n R)
  · exact Or.inl no
  have h := (light_failure_iff ops).mp no
  exact Or.inr ⟨h,light_of_profile _ h,compact_stable_failure h⟩

end RandomKripke
