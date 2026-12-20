import RandomKripke.LogExtensions
import RandomKripke.TestAssignments

/-! A logarithmic obstruction formulated directly for the truth sets of
diamond operands. They need not form a partition. -/
namespace RandomKripke

variable {n d r m : Nat} {R : Fin n → Fin n → Prop}

open Classical in
noncomputable def pointsOf (P : Fin n → Prop) :=
  (List.finRange n).filter (fun x => decide (P x))

theorem points_mem {P : Fin n → Prop} {x : Fin n} : x ∈ pointsOf P ↔ P x := by
  simp [pointsOf]

theorem points_nodup (P : Fin n → Prop) : (pointsOf P).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem points_cover {P : Fin n → Prop} {l : VertexSet n} (h : ∀ x, P x → x ∈ l) :
    (pointsOf P).length ≤ l.length :=
  (points_nodup _).length_le_of_subset (fun x hx => h x (points_mem.mp hx))

theorem pad_vertices (l : VertexSet n) (small : l.length ≤ m) (room : m ≤ n) :
    ∃ a : VertexSet n, a.length = m ∧ a.Nodup ∧ l ⊆ a := by
  let p := fun x => x ∈ l
  have le := Nat.le_trans (points_cover (P := p) (l := l) (fun _ h => h)) small
  obtain ⟨s,ls,nd,sub⟩ := extend_list (points_nodup p) le room
  exact ⟨s,ls,nd,fun _ h => sub (points_mem.mpr h)⟩

theorem fan_request (ext : fanExtension R d m) (room : m ≤ n) (a b : VertexSet n)
    (ha : a.length ≤ d) (hb : b.length+d ≤ m) (o : Fin n → Prop) :
    ∃ z, z ∉ b ∧ (∀ x ∈ a, R x z) ∧ ∀ x ∈ b, R z x ↔ o x := by
  obtain ⟨s,ls,ns,sa⟩ := pad_vertices a ha (by omega)
  obtain ⟨t,lt,nt,ts⟩ := pad_vertices (b++s) (m := m) (by simp [ls,hb]) room
  have sub : b ⊆ t := fun _ h => ts (List.mem_append_left _ h)
  obtain ⟨z,hz,incoming,out⟩ := ext s ls t lt ns nt
    (fun _ h => ts (List.mem_append_right _ h)) o
  exact ⟨z,fun h => hz (sub h),fun x hx => incoming x (sa hx),fun x hx => out x (sub hx)⟩

theorem representative_list (P : Fin d → Fin n → Prop) :
    ∃ l : VertexSet n, l.length ≤ d ∧ ∀ i, (∃ x, P i x) → ∃ x ∈ l, P i x := by
  classical
  suffices ∀ s : List (Fin d), ∃ l : VertexSet n, l.length ≤ s.length ∧
      ∀ i ∈ s, (∃ x, P i x) → ∃ x ∈ l, P i x by
    obtain ⟨l,le,ok⟩ := this (List.finRange d)
    exact ⟨l,by simpa using le,fun i => ok i (List.mem_finRange _)⟩
  intro s
  induction s with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons i s ih =>
    obtain ⟨l,le,all⟩ := ih
    by_cases h : ∃ x, P i x
    · obtain ⟨x,hx⟩ := h
      refine ⟨x::l,Nat.succ_le_succ le,?_⟩
      intro j hj ex
      rcases List.mem_cons.mp hj with rfl|mem
      · exact ⟨x,List.mem_cons_self,hx⟩
      obtain ⟨y,hy,yj⟩ := all j mem ex
      exact ⟨y,List.mem_cons_of_mem _ hy,yj⟩
    refine ⟨l,Nat.le.step le,?_⟩
    intro j hj ex
    rcases List.mem_cons.mp hj with rfl|mem
    · contradiction
    exact all j mem ex

theorem few_misses (clear : clearBlocks R r) (P : Fin n → Prop)
    (large : r ≤ (pointsOf P).length) :
    (pointsOf (fun x => ¬ reaches R P x)).length < r := by
  let a := pointsOf (fun x => ¬ reaches R P x)
  let b := pointsOf P
  apply Nat.lt_of_not_ge
  intro many
  apply clear (a.take r) (by simp [a,Nat.min_eq_left many]) (b.take r)
    (by simp [b,Nat.min_eq_left large]) (List.Pairwise.take (points_nodup _))
    (List.Pairwise.take (points_nodup _))
  intro x hx y hy e
  exact (points_mem.mp (List.mem_of_mem_take hx))
    ⟨y,e,points_mem.mp (List.mem_of_mem_take hy)⟩

def outsideLarge (P : Fin d → Fin n → Prop) (L : Fin d → Prop) (x : Fin n) :=
  ∃ j, P j x ∧ ¬ L j

/-- Large tests supply seed labels even if some tests overlap. -/
theorem large_seeds (P : Fin d → Fin n → Prop) (L : Fin d → Prop)
    (clear : clearBlocks R r)
    (small : (pointsOf (outsideLarge P L)).length ≤ m)
    (big : ∀ j, L j → m + d*r < (pointsOf (P j)).length)
    (j : Fin d) (hj : L j) :
    ∃ y, P j y ∧ (∀ i, P i y → L i) ∧ ∀ i, L i → reaches R (P i) y := by
  let bad := fun i => pointsOf (fun x => L i ∧ ¬ reaches R (P i) x)
  have count (i) : (bad i).length ≤ r := by
    by_cases h : L i
    · have low := Nat.mul_le_mul_right r (show 1 ≤ d from Nat.zero_lt_of_lt i.isLt)
      rw [Nat.one_mul] at low
      have hi := big i h
      exact Nat.le_trans (points_cover (l := pointsOf (fun x => ¬ reaches R (P i) x))
        (fun _ e => points_mem.mpr e.2)) (Nat.le_of_lt (few_misses clear _ (by omega)))
    have none : (bad i).length ≤ ([] : VertexSet n).length :=
      points_cover (fun _ e => (h e.1).elim)
    exact Nat.le_trans none (Nat.zero_le _)
  let misses := (List.finRange d).flatMap bad
  have bound : misses.length ≤ d*r := by
    unfold misses
    rw [List.length_flatMap]
    have u := tally_mono (List.finRange d) (f := fun i => (bad i).length)
      (g := fun _ => r) (fun i _ => count i)
    rw [tally_const,List.length_finRange] at u
    exact u
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt (big j hj)
  apply Nat.le_trans _ (show (pointsOf (outsideLarge P L) ++ misses).length ≤ m+d*r by
    rw [List.length_append]; omega)
  apply points_cover
  intro x hx
  apply Classical.byContradiction
  intro out
  apply no
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    exact Classical.byContradiction (fun e => out (List.mem_append_left _
      (points_mem.mpr ⟨i,hi,e⟩)))
  intro i hi
  apply Classical.byContradiction
  intro miss
  exact out (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,points_mem.mpr ⟨hi,miss⟩⟩))

/-- The small tests need only be small in union. A witness missing each
non-universal test prevents the new label from belonging to that test. -/
theorem separated_compatible (P : Fin d → Fin n → Prop) (L : Fin d → Prop)
    (ext : fanExtension R d m) (room : m ≤ n) (clear : clearBlocks R r)
    (small : (pointsOf (outsideLarge P L)).length + 2*d ≤ m)
    (big : ∀ j, L j → m+d*r < (pointsOf (P j)).length) :
    compatible R P L := by
  classical
  refine ⟨?_,large_seeds (m := m) P L clear (by omega) big⟩
  intro O
  obtain ⟨a,la,avoids⟩ := representative_list (fun j x => ¬ reaches R (P j) x)
  let u := pointsOf (outsideLarge P L)
  obtain ⟨b,lb,hits⟩ := representative_list (fun j x => P j x ∧ x ∉ u)
  let o := fun x => if x ∈ u then O x else True
  obtain ⟨z,out,hz,zo⟩ := fan_request ext room a (u++b) la
    (by rw [List.length_append]; unfold u; omega) o
  have safe (i) (hi : P i z) : L i ∧ ∀ x, reaches R (P i) x := by
    constructor
    · apply Classical.byContradiction
      intro no
      exact out (List.mem_append_left _ (points_mem.mpr ⟨i,hi,no⟩))
    intro x
    apply Classical.byContradiction
    intro miss
    obtain ⟨v,hv,no⟩ := avoids i ⟨x,miss⟩
    exact no ⟨z,hz v hv,hi⟩
  refine ⟨z,safe,?_⟩
  intro j
  by_cases h : L j
  · have low := big j h
    have exists_good : ∃ x, P j x ∧ x ∉ u := by
      apply Classical.byContradiction
      intro no
      have le := points_cover (P := P j) (l := u) (fun x hx =>
        Classical.byContradiction fun out => no ⟨x,hx,out⟩)
      unfold u at le
      omega
    -- Use representatives outside the small union, even for overlapping tests.
    obtain ⟨x,hx,outx⟩ := exists_good
    obtain ⟨y,hy,py⟩ := hits j ⟨x,hx,outx⟩
    exact iff_of_true ⟨y,(zo y (List.mem_append_right _ hy)).mpr
      (by simp [o,py.2]),py.1⟩ (Or.inl h)
  constructor
  · rintro ⟨x,e,hx⟩
    have mem : x ∈ u := points_mem.mpr ⟨j,hx,h⟩
    have ox := (zo x (List.mem_append_left _ mem)).mp e
    exact Or.inr ⟨x,by simpa [o,mem] using ox,hx⟩
  rintro (hj|⟨x,ox,hx⟩)
  · contradiction
  have mem : x ∈ u := points_mem.mpr ⟨j,hx,h⟩
  exact ⟨x,(zo x (List.mem_append_left _ mem)).mpr (by simp [o,mem,ox]),hx⟩

def largeTest (P : Fin d → Fin n → Prop) (i : Fin d) :=
  fanWidth d n + d * blockWidth n < (pointsOf (P i)).length

def logMass (P : Fin d → Fin n → Prop) :=
  fanWidth d n - 2*d < (pointsOf (outsideLarge P (largeTest P))).length

theorem log_compatible (reg : logRegular d n R) (P : Fin d → Fin n → Prop) (h : ¬ logMass P) :
    compatible R P (largeTest P) := by
  obtain ⟨lo,hi,ext,clear⟩ := reg
  unfold logMass at h
  exact separated_compatible P _ ext hi clear (by omega) (fun _ h => h)

theorem fair_log_compatible (d : Nat) :
    fairLimit (fun n R => ∀ P : Fin d → Fin n → Prop,
      ¬ logMass P → compatible R P (largeTest P)) :=
  fairTypical.mono (P := logRegular d)
    (Q := fun n R => ∀ P : Fin d → Fin n → Prop, ¬ logMass P → compatible R P (largeTest P))
    (fair_log_regular d) (fun _ _ h => log_compatible h)

end RandomKripke
