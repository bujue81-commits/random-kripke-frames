import RandomKripke.CycleExtensions

/-! A sparse partition that is absent with high probability.
No distribution on valuations is used. -/

namespace RandomKripke

variable {n : Nat}

def blank {X : Type} (R : X → X → Prop) (s t : List X) :=
  ∀ x ∈ s, ∀ y ∈ t, ¬ R x y

theorem blank_iff (s t : VertexSet n) (w : FairWord n) :
    blank (fairRows n w) s t ↔ absent (grid s t) w := by
  constructor
  · rintro h ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := (grid_mem s t (x,y)).mp hxy
    exact h x hx y hy
  · exact fun h x hx y hy => h (x,y) ((grid_mem s t (x,y)).mpr ⟨hx,hy⟩)

theorem list_event_bound (m : Nat) (P : VertexSet n → FairWord n → Prop) (d b : Nat)
    (h : ∀ s, s.length = m → d * eventCount (P s) ≤ b) :
    d * eventCount (fun w => ∃ s, s.length = m ∧ P s w) ≤ n^m * b := by
  refine Nat.le_trans ?_ (bad_count_lists m (fun s w => ¬P s w)
    (List.finRange (wordCount n)) d b h)
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  rintro w hw ⟨s,hs,hp⟩
  exact hw s hs hp

def bigBlank (r : Nat) (w : FairWord n) :=
  ∃ s : VertexSet n, s.length = r ∧ s.Nodup ∧ blank (fairRows n w) s s

def tripleBlank (r : Nat) (w : FairWord n) :=
  ∃ s : VertexSet n, s.length = r ∧ ∃ t : VertexSet n, t.length = r ∧
    (s++t).Nodup ∧ blank (fairRows n w) s s ∧ blank (fairRows n w) t (s++t)

def nearlyHit (a b : Nat) (w : FairWord n) :=
  ∃ s : VertexSet n, s.length = a ∧ ∃ t : VertexSet n, t.length = b ∧
    s.Nodup ∧ t.Nodup ∧ ∀ x, x ∉ t → ∃ y ∈ s, fairRows n w x y

theorem big_blank_count (n r : Nat) :
    2^(r*r) * eventCount (n := n) (bigBlank r) ≤ n^r * wordCount n := by
  apply list_event_bound r (fun s w => s.Nodup ∧ blank (fairRows n w) s s)
  intro s hs
  by_cases hd : s.Nodup
  · have h := absent_count (grid s s) (grid_nodup hd hd)
    rw [grid_length,hs] at h
    rw [← h]
    apply Nat.mul_le_mul_left
    exact event_mono (fun w hw => (blank_iff _ _ w).mp hw.2)
  · rw [event_none (by simp [hd]),Nat.mul_zero]
    exact Nat.zero_le _

theorem triple_blank_count (n r : Nat) :
    2^(r*r+r*(r+r)) * eventCount (n := n) (tripleBlank r) ≤ n^(r+r) * wordCount n := by
  rw [Nat.pow_add n,Nat.mul_assoc (n^r)]
  unfold tripleBlank
  apply list_event_bound
  intro s hs
  apply list_event_bound
  intro t ht
  by_cases hd : (s++t).Nodup
  · obtain ⟨ds,dt,dis⟩ := List.nodup_append.mp hd
    have nd : (grid s s ++ grid t (s++t)).Nodup := by
      refine List.nodup_append.mpr ⟨grid_nodup ds ds,grid_nodup dt hd,?_⟩
      rintro ⟨x,y⟩ h ⟨z,v⟩ g e
      exact dis x ((grid_mem _ _ _).mp h).1 z ((grid_mem _ _ _).mp g).1
        (congrArg Prod.fst e)
    have h := absent_count _ nd
    rw [List.length_append,grid_length,grid_length,List.length_append,hs,ht] at h
    rw [← h]
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨_,a,b⟩ e he
    rcases List.mem_append.mp he with hl | hr
    · exact (blank_iff _ _ w).mp a e hl
    · exact (blank_iff _ _ w).mp b e hr
  · rw [event_none (by simp [hd]),Nat.mul_zero]
    exact Nat.zero_le _

theorem nearly_hit_count (n a b : Nat) :
    (2^a)^(n-b) * eventCount (n := n) (nearlyHit a b) ≤
      n^(a+b) * ((2^a-1)^(n-b) * wordCount n) := by
  rw [Nat.pow_add n,Nat.mul_assoc (n^a)]
  unfold nearlyHit
  apply list_event_bound
  intro s hs
  apply list_event_bound
  intro t ht
  by_cases hd : s.Nodup ∧ t.Nodup
  · obtain ⟨l,hl,ll,mem⟩ := complement_list t hd.2
    have eq := pattern_count (fun _ => True) s [] l hd.1 hl
      (fun _ _ _ _ _ => Iff.rfl)
    have zero : l.filter (fun x => decide (x ∈ ([] : VertexSet n))) = [] := by simp
    rw [zero,List.length_nil,Nat.sub_zero,ll,hs,ht,event_all (fun _ => trivial)] at eq
    rw [← eq]
    apply Nat.mul_le_mul_left
    apply event_mono
    rintro w ⟨_,_,hit⟩
    refine ⟨trivial,fun x hx => ⟨(fun h => by cases h),?_⟩⟩
    intro miss
    obtain ⟨y,hy,he⟩ := hit x ((mem x).mp hx)
    exact False.elim (miss y hy he)
  · rw [event_none (by grind),Nat.mul_zero]
    exact Nat.zero_le _

theorem three_scale {t n : Nat} (ht : 20 ≤ t) (hn : 2^(6*t) ≤ n) :
    24*t + 2^(5*t)*(7*t*(5*t+24*t)+t) ≤ n := by
  have h₁ : t ≤ 2*(t-10) := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  rw [show 2*(t-10)*(2*(t-10)) = 4*((t-10)*(t-10)) by
        rw [show 4 = 2*2 by decide]; ac_rfl] at h₂
  have h₃ := square_le_power (t-10) (by omega)
  have h₄ : 2^t = 1024 * 2^(t-10) := by
    rw [show 1024 = 2^10 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have ht' := Nat.mul_le_mul_left t (by omega : 1 ≤ t)
  rw [Nat.mul_one] at ht'
  have h₅ : 24*t + (7*t*(5*t+24*t)+t) ≤ 2^t := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm t 5,Nat.mul_left_comm t 24]
    omega
  have hh := Nat.mul_le_mul_left (2^(5*t)) h₅
  rw [Nat.mul_add,← Nat.pow_add,show 5*t+t=6*t by omega] at hh
  have hz := Nat.mul_le_mul_right (24*t) (show 1 ≤ 2^(5*t) from Nat.two_pow_pos _)
  omega

theorem scaled_union {n d m t e : Nat} (P : FairWord n → Prop)
    (h : 2^e * eventCount P ≤ n^m * wordCount n)
    (hn : n ≤ 2^d) (he : d*m+t ≤ e) : 2^t * eventCount P ≤ wordCount n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d*m))
  rw [← Nat.mul_assoc,← Nat.pow_add]
  have b := Nat.mul_le_mul_right (wordCount n) (Nat.pow_le_pow_left hn m)
  rw [← Nat.pow_mul] at b
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
    (Nat.le_trans h b)

theorem three_block_rate {n t : Nat} (ht : 20 ≤ t) (lo : 2^(6*t) ≤ n) (hi : n ≤ 2^(7*t)) :
    2^t * eventCount (n := n) (fun w =>
      bigBlank (8*t) w ∨ tripleBlank (5*t) w ∨ nearlyHit (5*t) (24*t) w) ≤
      3*wordCount n := by
  have ht' := Nat.mul_le_mul_left t (by omega : 1 ≤ t)
  rw [Nat.mul_one] at ht'
  have h₁ := scaled_union _ (big_blank_count n (8*t)) hi
    (t := t) (by simp only [Nat.mul_assoc,Nat.mul_left_comm t 8]; omega)
  have h₂ := scaled_union _ (triple_blank_count n (5*t)) hi
    (t := t) (by simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm t 5]; omega)
  let k := 5*t+24*t
  let r := n-24*t
  let d := 2^(5*t)
  have hd : 0 < d := Nat.two_pow_pos _
  have h₃ : 2^t * eventCount (n := n) (nearlyHit (5*t) (24*t)) ≤ wordCount n := by
    have hh : d*(7*t*k+t) ≤ r := by
      unfold d k r
      have := three_scale ht lo
      omega
    have hb := fair_blocks d (7*t*k+t) r hd hh
    have hu := Nat.pow_le_pow_left hi k
    rw [← Nat.pow_mul] at hu
    have ha := Nat.mul_le_mul_right ((d-1)^r) (Nat.mul_le_mul_left (2^t) hu)
    rw [← Nat.pow_add,Nat.add_comm t] at ha
    have hc := nearly_hit_count n (5*t) (24*t)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) hd)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left (2^t) hc)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ha hb)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (event_union _ _))
  rw [Nat.mul_add]
  have h₄ := Nat.mul_le_mul_left (2^t)
    (event_union (n := n) (tripleBlank (5*t)) (nearlyHit (5*t) (24*t)))
  rw [Nat.mul_add] at h₄
  omega

theorem extend_list {l : VertexSet n} {k : Nat} (hd : l.Nodup)
    (lo : l.length ≤ k) (hi : k ≤ n) : ∃ u : VertexSet n, u.length = k ∧ u.Nodup ∧ l ⊆ u := by
  obtain ⟨s,hs,ls,mem⟩ := complement_list l hd
  refine ⟨l ++ s.take (k-l.length),?_,?_,fun {_} hx => List.mem_append_left _ hx⟩
  · rw [List.length_append,List.length_take,ls]
    omega
  · refine List.nodup_append.mpr ⟨hd,List.Pairwise.take hs,?_⟩
    rintro x hx _ hy rfl
    exact (mem x).mp (List.mem_of_mem_take hy) hx

def blockWitness {X : Type} (R : X → X → Prop) :=
  ∃ A C D : X → Prop,
    (∀ x, A x → ¬ C x) ∧
    (∀ x, A x → ∀ y, A y → ¬ R x y) ∧
    (∀ x, C x → ∀ y, A y ∨ C y → ¬ R x y) ∧
    (∀ x, D x → ∀ y, D y → ¬ R x y) ∧
    (∀ x, ¬ A x → ¬ C x → ¬ D x →
       (∃ y, A y ∧ R x y) ∧ (∃ y, C y ∧ R x y))

theorem block_witness_bad {t : Nat} {w : FairWord n} (hn : 24*t ≤ n)
    (h : blockWitness (fairRows n w)) :
    bigBlank (8*t) w ∨ tripleBlank (5*t) w ∨ nearlyHit (5*t) (24*t) w := by
  classical
  obtain ⟨A,C,D,dis,aa,ca,dd,hits⟩ := h
  let L := fun P : Fin n → Prop => (List.finRange n).filter (fun x => decide (P x))
  have mem (P : Fin n → Prop) (x) : x ∈ L P ↔ P x := by simp [L,List.mem_finRange]
  have nd (P : Fin n → Prop) : (L P).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange n)
  by_cases large : bigBlank (8*t) w
  · exact Or.inl large
  have small (P : Fin n → Prop)
      (hp : ∀ x, P x → ∀ y, P y → ¬ fairRows n w x y) : (L P).length < 8*t := by
    apply Nat.lt_of_not_ge
    intro he
    refine large ⟨(L P).take (8*t),by rw [List.length_take]; omega,
      List.Pairwise.take (nd P),?_⟩
    exact fun x hx y hy => hp x ((mem P x).mp (List.mem_of_mem_take hx)) y
      ((mem P y).mp (List.mem_of_mem_take hy))
  have sa := small A aa
  have sc := small C (fun x hx y hy => ca x hx y (Or.inr hy))
  have sd := small D dd
  let U := L (fun x => A x ∨ C x ∨ D x)
  have sub : U ⊆ L A ++ L C ++ L D := by
    intro x hx
    simp only [List.mem_append,mem]
    exact or_assoc.mpr ((mem _ x).mp hx)
  have size := (nd _).length_le_of_subset sub
  rw [List.length_append,List.length_append] at size
  obtain ⟨l,ll,ld,ul⟩ := extend_list (l := U) (nd _) (by unfold U at *; omega) hn
  by_cases nh : nearlyHit (5*t) (24*t) w
  · exact Or.inr (Or.inr nh)
  have lower (P : Fin n → Prop) (hh : ∀ x, x ∉ l → ∃ y, P y ∧ fairRows n w x y) :
      5*t ≤ (L P).length := by
    apply Nat.le_of_not_lt
    intro he
    obtain ⟨s,ls,ds,ps⟩ := extend_list (nd P) (Nat.le_of_lt he) (by omega)
    refine nh ⟨s,ls,l,ll,ds,ld,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := hh x hx
    exact ⟨y,ps ((mem P y).mpr hy),e⟩
  have hh (x) (hx : x ∉ l) := by
    have no : ¬ (A x ∨ C x ∨ D x) := fun h => hx (ul ((mem _ x).mpr h))
    exact hits x (by grind) (by grind) (by grind)
  have la := lower A (fun x hx => (hh x hx).1)
  have lc := lower C (fun x hx => (hh x hx).2)
  let s := (L A).take (5*t)
  let v := (L C).take (5*t)
  have fromA (x) (hx : x ∈ s) := (mem A x).mp (List.mem_of_mem_take hx)
  have fromC (x) (hx : x ∈ v) := (mem C x).mp (List.mem_of_mem_take hx)
  refine Or.inr (Or.inl ⟨s,by simp [s,Nat.min_eq_left la],v,by simp [v,Nat.min_eq_left lc],
    ?_,fun x hx y hy => aa x (fromA x hx) y (fromA y hy),?_⟩)
  · refine List.nodup_append.mpr ⟨List.Pairwise.take (nd A),List.Pairwise.take (nd C),?_⟩
    rintro x hx _ hy rfl
    exact dis x (fromA x hx) (fromC x hy)
  · intro x hx y hy
    exact ca x (fromC x hx) y ((List.mem_append.mp hy).imp (fromA y) (fromC y))

theorem fair_no_blocks : fairLimit (fun _ R => ¬ blockWitness R) := by
  intro k _
  let T := 20+3*k
  refine ⟨2^(6*T),?_⟩
  intro n hn
  have hn' := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have ht := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  let t := n.log2 / 6
  have ht' : T ≤ t := by unfold t; omega
  have big : 20 ≤ t := by unfold T at ht'; omega
  have lo := (Nat.le_log2 (by omega : n ≠ 0)).mp (by unfold t; omega : 6*t ≤ n.log2)
  have hi : n ≤ 2^(7*t) := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold t at *; omega))
  have room := three_scale big lo
  have b := three_block_rate big lo hi
  have mono : fairFailures (fun _ R => ¬ blockWitness R) n ≤
      eventCount (n := n) (fun w => bigBlank (8*t) w ∨ tripleBlank (5*t) w ∨
        nearlyHit (5*t) (24*t) w) := by
    apply bad_count_mono
    exact fun _ hno hw => hno (block_witness_bad (by omega) hw)
  have h := Nat.le_trans (Nat.mul_le_mul_left _ mono) b
  have largest : 3*k < 2^t := by
    have := Nat.lt_two_pow_self (n := t)
    unfold T at ht'
    omega
  have pos : 0 < wordCount n := Nat.two_pow_pos _
  have strict := Nat.mul_lt_mul_of_pos_right largest pos
  apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
  apply Nat.lt_of_le_of_lt _ strict
  rw [Nat.mul_left_comm, Nat.mul_comm 3 k, Nat.mul_assoc]
  exact Nat.mul_le_mul_left k h

end RandomKripke
