import RandomKripke.FiniteProposal

/-! Arbitrary finite one-point extension requests in the fair ordered-pair
model. Both directions and the new loop can be prescribed. -/

namespace RandomKripke

variable {n : Nat}

def profileOn {X : Type} (R : X → X → Prop) (l : List X)
    (i o : X → Prop) (b : Prop) (z : X) :=
  (R z z ↔ b) ∧ ∀ x ∈ l, (R x z ↔ i x) ∧ (R z x ↔ o x)

def extendsUpTo {X : Type} (R : X → X → Prop) (m : Nat) :=
  ∀ (l : List X), l.Nodup → l.length ≤ m → ∀ (i o : X → Prop) (b : Prop),
    ∃ z, z ∉ l ∧ profileOn R l i o b z

def matchesBits (l : EdgeList n) (P : Fin n → Fin n → Prop) (w : FairWord n) :=
  ∀ e ∈ l, fairRows n w e.1 e.2 ↔ P e.1 e.2

theorem matches_stable {l : EdgeList n} {x y : Fin n} (P : Fin n → Fin n → Prop)
    (h : (x,y) ∉ l) (w : FairWord n) :
    matchesBits l P (flipEdge x y w) ↔ matchesBits l P w := by
  unfold matchesBits
  apply forall_congr'
  rintro ⟨i,j⟩
  by_cases e : (i,j) ∈ l
  · rw [flip_edge_other w (by grind : x ≠ i ∨ y ≠ j)]
  · simp [e]

theorem matches_count (l : EdgeList n) (P : Fin n → Fin n → Prop)
    (p : FairWord n → Prop) (hl : l.Nodup)
    (keep : ∀ e ∈ l, ∀ w, p (flipEdge e.1 e.2 w) ↔ p w) :
    2^l.length * eventCount (fun w => p w ∧ matchesBits l P w) = eventCount p := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact event_congr (by simp [matchesBits])
  | cons e l ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp hl
    have tail := ih nd (fun j hj => keep j (List.mem_cons_of_mem _ hj))
    let q := fun w => p w ∧ matchesBits l P w
    let t := fun w => ¬ (fairRows n w e.1 e.2 ↔ P e.1 e.2)
    have half := fair_half (fun w => ¬ q w) t (flipEdge e.1 e.2)
      (flip_edge_twice _ _) (fun w => not_congr (and_congr
        (keep e (by simp) w) (matches_stable P hne w))) (by
        intro w
        unfold t
        rw [flip_edge_self]
        grind)
    have he : (fun w => ¬ (p w ∧ matchesBits (e::l) P w)) = fun w => ¬ q w ∨ t w := by
      funext w
      simp only [q,t,matchesBits,List.forall_mem_cons]
      grind
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,eventCount,he,half]
    exact tail

def incident (l : List (Fin n)) (z : Fin n) : EdgeList n :=
  (z,z) :: (l.map (fun x => (x,z)) ++ l.map (fun x => (z,x)))

theorem incident_mem {l : List (Fin n)} {z x y : Fin n} :
    (x,y) ∈ incident l z ↔
      (x = z ∧ y = z) ∨ (x ∈ l ∧ y = z) ∨ (x = z ∧ y ∈ l) := by
  simp [incident]
  grind

theorem incident_nd {l : List (Fin n)} {z : Fin n} (hl : l.Nodup) (hz : z ∉ l) :
    (incident l z).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp [hz],List.nodup_append.mpr ⟨?_,?_,?_⟩⟩
  · exact mapped_nodup _ hl _ (fun _ _ e => congrArg Prod.fst e)
  · exact mapped_nodup _ hl _ (fun _ _ e => congrArg Prod.snd e)
  · intro a ha b hb
    simp only [List.mem_map] at ha hb
    grind

def profileBits (i o : Fin n → Prop) (b : Prop) (z x y : Fin n) :=
  if x = z then (if y = z then b else o y) else i x

theorem profile_matches (l : List (Fin n)) (i o : Fin n → Prop) (b : Prop) (z : Fin n)
    (hz : z ∉ l) (w : FairWord n) :
    profileOn (fairRows n w) l i o b z ↔ matchesBits (incident l z) (profileBits i o b z) w := by
  constructor
  · rintro ⟨loop,h⟩ ⟨x,y⟩ he
    rcases incident_mem.mp he with ⟨rfl,rfl⟩ | ⟨hx,rfl⟩ | ⟨rfl,hy⟩
    · simpa [profileBits] using loop
    · have ne : x ≠ y := by grind
      simpa [profileBits,ne] using (h x hx).1
    · have ne : y ≠ x := by grind
      simpa [profileBits,ne] using (h y hy).2
  · intro h
    refine ⟨by simpa [profileBits] using h (z,z) (by simp [incident]),?_⟩
    intro x hx
    have ne : x ≠ z := by grind
    exact ⟨by simpa [profileBits,ne] using h (x,z) (by simp [incident,hx]),
      by simpa [profileBits,ne] using h (z,x) (by simp [incident,hx])⟩

def profileFound (l s : List (Fin n)) (i o : Fin n → Prop) (b : Prop) (w : FairWord n) :=
  ∃ z ∈ s, profileOn (fairRows n w) l i o b z

def profileCount (m : Nat) := 2^(m+m+1)

theorem no_profile_count (l s : List (Fin n)) (i o : Fin n → Prop) (b : Prop)
    (hl : l.Nodup) (hs : s.Nodup) (dis : ∀ x ∈ s, x ∉ l) :
    (profileCount l.length)^s.length *
      badCount (profileFound l s i o b) (List.finRange (wordCount n)) =
      (profileCount l.length-1)^s.length * wordCount n := by
  induction s with
  | nil =>
    rw [bad_count_full _ (by simp [profileFound]),List.length_finRange]
    simp
  | cons z s ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hs
    have out : z ∉ l := dis z (by simp)
    have ds := fun x hx => dis x (List.mem_cons_of_mem z hx)
    let p := fun w => ¬ profileFound l s i o b w
    have keep : ∀ e ∈ incident l z, ∀ w, p (flipEdge e.1 e.2 w) ↔ p w := by
      rintro ⟨x,y⟩ he w
      have hit := incident_mem.mp he
      unfold p profileFound
      apply not_congr
      apply exists_congr
      intro u
      by_cases hu : u ∈ s
      · have ne : z ≠ u := by grind
        have hnot : (x,y) ∉ incident l u := by rw [incident_mem]; grind
        rw [profile_matches l i o b u (ds u hu),profile_matches l i o b u (ds u hu)]
        exact and_congr Iff.rfl (matches_stable _ hnot _)
      · simp [hu]
    have count := matches_count _ (profileBits i o b z) p (incident_nd hl out) keep
    let D := profileCount l.length
    let full := List.finRange (wordCount n)
    let A := badCount (profileFound l s i o b) full
    let B := badCount (profileFound l (z::s) i o b) full
    let C := eventCount (fun w => p w ∧ matchesBits (incident l z) (profileBits i o b z) w)
    have hA : eventCount p = A := by simp [p,eventCount,A,full]
    have mult : D*C = A := by
      rw [← hA,← count]
      simp [D,profileCount,C,incident]
    have sum : B+C = A := by
      have split := event_split p (matchesBits (incident l z) (profileBits i o b z))
      have beq : B = eventCount (fun w => p w ∧
          ¬ matchesBits (incident l z) (profileBits i o b z) w) := by
        unfold B full eventCount
        congr 1
        funext w
        simp [p,profileFound,← profile_matches _ _ _ _ _ out]
        grind
      rw [beq,Nat.add_comm,← hA]
      exact split
    have pos : 0 < D := Nat.pow_pos (by decide)
    have step : D*B = (D-1)*A := by
      have tmp := congrArg (fun t => D*t) sum
      rw [Nat.mul_add,mult] at tmp
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    change D^(z::s).length * B = (D-1)^(z::s).length * wordCount n
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,step,Nat.pow_succ,
      ← Nat.mul_assoc,Nat.mul_comm (D^s.length),Nat.mul_assoc,ih nd ds]
    ac_rfl

open Classical in
noncomputable def bitChoices {X : Type} : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x::l => (bitChoices l).map (fun p y => x = y ∨ p y) ++
      (bitChoices l).map (fun p y => x ≠ y ∧ p y)

theorem bit_choices_length {X : Type} (l : List X) : (bitChoices l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [bitChoices,ih,Nat.pow_succ,Nat.mul_two]

theorem bit_choices_cover {X : Type} (l : List X) (p : X → Prop) :
    ∃ f ∈ bitChoices l, ∀ x ∈ l, f x ↔ p x := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x l ih =>
    obtain ⟨g,hg,he⟩ := ih
    by_cases h : p x
    · refine ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩),?_⟩
      intro y hy
      by_cases e : x = y
      · simp [← e,h]
      · simp [e,he y ((List.mem_cons.mp hy).resolve_left (Ne.symm e))]
    · refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩),?_⟩
      intro y hy
      by_cases e : x = y
      · simp [← e,h]
      · simp [e,he y ((List.mem_cons.mp hy).resolve_left (Ne.symm e))]

def exactExtensions (R : Fin n → Fin n → Prop) (m : Nat) (b : Prop) :=
  ∀ l : List (Fin n), l.length = m → l.Nodup → ∀ i o,
    ∃ z, z ∉ l ∧ profileOn R l i o b z

theorem extension_count (n m : Nat) (b : Prop) :
    (profileCount m)^(n-m) * fairFailures (fun _ R => exactExtensions R m b) n ≤
      n^m * (2^m * (2^m * ((profileCount m-1)^(n-m) * wordCount n))) := by
  let P := fun (l : List (Fin n)) (w : FairWord n) => l.Nodup → ∀ i o,
    ∃ z, z ∉ l ∧ profileOn (fairRows n w) l i o b z
  apply bad_count_lists (n := n) m P (List.finRange (wordCount n))
  intro l len
  by_cases nd : l.Nodup
  · obtain ⟨s,hs,ls,mem⟩ := complement_list l nd
    let B := (profileCount m-1)^(n-m) * wordCount n
    let D := (profileCount m)^(n-m)
    let full := List.finRange (wordCount n)
    let F := fun i w => ∀ o ∈ bitChoices l, profileFound l s i o b w
    have hi (i) : D * badCount (F i) full ≤ 2^m * B := by
      rw [← len,← bit_choices_length]
      apply bad_count_universal
      intro o
      have count := no_profile_count l s i o b nd hs (fun x hx => (mem x).mp hx)
      rw [ls,len] at count
      exact Nat.le_of_eq count
    have hall := bad_count_universal F full (bitChoices l) D _ hi
    rw [bit_choices_length,len] at hall
    apply Nat.le_trans _ hall
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro w h _ i o
    obtain ⟨i',mi,ei⟩ := bit_choices_cover l i
    obtain ⟨o',mo,eo⟩ := bit_choices_cover l o
    obtain ⟨z,hz,loop,e⟩ := h i' mi o' mo
    exact ⟨z,(mem z).mp hz,loop,fun x hx =>
      ⟨(e x hx).1.trans (ei x hx),(e x hx).2.trans (eo x hx)⟩⟩
  · have zero (s : List (FairWord n)) : badCount (P l) s = 0 := by
      induction s with
      | nil => rfl
      | cons a s ih =>
        have h : P l a := fun he => False.elim (nd he)
        simp [badCount,h,ih]
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _

theorem fair_exact_extensions (m : Nat) (b : Prop) :
    fairLimit (fun _ R => exactExtensions R m b) := by
  let D := profileCount m
  let C := ((m+1+m)*D)^(m+1)
  let K := 2^m * (2^m*C)
  have pos : 0 < D := Nat.pow_pos (by decide)
  intro t _
  refine ⟨t*K+m+1,?_⟩
  intro n hn
  have h := geometric_polynomial (D-1) (n-m) m (m+1) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel (by omega : m ≤ n),Nat.sub_add_cancel pos] at h
  let bad := fairFailures (fun _ R => exactExtensions R m b) n
  have rate : n*bad ≤ K*wordCount n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n-m) pos)
    calc
      _ = n*(D^(n-m)*bad) := by ac_rfl
      _ ≤ n*(n^m*(2^m*(2^m*((D-1)^(n-m)*wordCount n)))) :=
        Nat.mul_le_mul_left _ (extension_count n m b)
      _ = (2^m*2^m)*((n^(m+1)*(D-1)^(n-m))*wordCount n) := by rw [Nat.pow_succ n m]; ac_rfl
      _ ≤ (2^m*2^m)*((C*D^(n-m))*wordCount n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = _ := by unfold K; ac_rfl
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = t*(n*bad) := by ac_rfl
    _ ≤ t*(K*wordCount n) := Nat.mul_le_mul_left t rate
    _ = t*K*wordCount n := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

theorem fair_signed_extensions (m : Nat) : fairLimit (fun _ R => extendsUpTo R m) := by
  have step (d : Nat) : fairLimit (fun _ R => ∀ b, exactExtensions R d b) := by
    apply fairTypical.mono
      (P := fun _ R => exactExtensions R d True ∧ exactExtensions R d False)
      (Q := fun _ R => ∀ b, exactExtensions R d b)
      (fairTypical.meet (P := fun _ R => exactExtensions R d True)
        (Q := fun _ R => exactExtensions R d False)
        (fair_exact_extensions d True) (fair_exact_extensions d False))
    intro _ _ h b
    by_cases hb : b
    · rw [propext (iff_true_intro hb)]
      exact h.1
    · rw [propext (iff_false_intro hb)]
      exact h.2
  induction m with
  | zero =>
    apply fairTypical.mono (P := fun _ R => ∀ b, exactExtensions R 0 b)
      (Q := fun _ R => extendsUpTo R 0) (step 0)
    intro _ _ h l nd le i o b
    exact h b l (by omega) nd i o
  | succ m ih =>
    apply fairTypical.mono
      (P := fun _ R => extendsUpTo R m ∧ ∀ b, exactExtensions R (m+1) b)
      (Q := fun _ R => extendsUpTo R (m+1))
      (fairTypical.meet (P := fun _ R => extendsUpTo R m)
        (Q := fun _ R => ∀ b, exactExtensions R (m+1) b) ih (step _))
    intro _ _ h l nd le i o b
    rcases Nat.eq_or_lt_of_le le with he | hl
    · exact h.2 b l he nd i o
    exact h.1 l nd (by omega) i o b

end RandomKripke
