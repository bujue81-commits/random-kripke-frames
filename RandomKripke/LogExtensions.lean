import RandomKripke.ThreeBlocks
import RandomKripke.SignedExtensions

/-! Requests on logarithmically many destinations, but only a fixed number
of incoming edges. The asymmetry saves a factor of two in the leading term. -/
namespace RandomKripke

variable {n : Nat}

def fanEdges (a b : VertexSet n) (z : Fin n) : EdgeList n :=
  a.map (fun x => (x,z)) ++ b.map (fun x => (z,x))

theorem fan_edges_mem {a b : VertexSet n} {x y z : Fin n} :
    (x,y) ∈ fanEdges a b z ↔ (x ∈ a ∧ y = z) ∨ (x = z ∧ y ∈ b) := by
  simp [fanEdges]
  grind

theorem fan_edges_nodup {a b : VertexSet n} {z : Fin n} (ha : a.Nodup)
    (hb : b.Nodup) (out : z ∉ b) : (fanEdges a b z).Nodup := by
  refine List.nodup_append.mpr ⟨mapped_nodup _ ha _ (fun _ _ h => congrArg Prod.fst h),
    mapped_nodup _ hb _ (fun _ _ h => congrArg Prod.snd h),?_⟩
  intro x hx y hy e
  simp only [List.mem_map] at hx hy
  grind

def fanBits (o : Fin n → Prop) (z x y : Fin n) := x = z → o y

def hasFan (a b s : VertexSet n) (o : Fin n → Prop) (w : FairWord n) :=
  ∃ z ∈ s, matchesBits (fanEdges a b z) (fanBits o z) w

theorem no_fan_count (a b s : VertexSet n) (o : Fin n → Prop)
    (ha : a.Nodup) (hb : b.Nodup) (sub : a ⊆ b) (hs : s.Nodup)
    (dis : ∀ z ∈ s, z ∉ b) :
    (2^(a.length+b.length))^s.length *
      badCount (hasFan a b s o) (List.finRange (wordCount n)) =
        (2^(a.length+b.length)-1)^s.length * wordCount n := by
  induction s with
  | nil =>
    rw [bad_count_full _ (by simp [hasFan]),List.length_finRange]
    simp
  | cons z s ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp hs
    have out := dis z (by simp)
    have ds := fun x hx => dis x (List.mem_cons_of_mem z hx)
    let p := fun w => ¬ hasFan a b s o w
    have keep : ∀ e ∈ fanEdges a b z, ∀ w, p (flipEdge e.1 e.2 w) ↔ p w := by
      rintro ⟨x,y⟩ he w
      have hit := fan_edges_mem.mp he
      unfold p hasFan
      apply not_congr
      apply exists_congr
      intro u
      by_cases hu : u ∈ s
      · have ne : z ≠ u := by grind
        have outside := ds u hu
        have hnot : (x,y) ∉ fanEdges a b u := by rw [fan_edges_mem]; grind
        exact and_congr Iff.rfl (matches_stable _ hnot _)
      · simp [hu]
    have count := matches_count _ (fanBits o z) p (fan_edges_nodup ha hb out) keep
    let D := 2^(a.length+b.length)
    let full := List.finRange (wordCount n)
    let A := badCount (hasFan a b s o) full
    let B := badCount (hasFan a b (z::s) o) full
    let C := eventCount (fun w => p w ∧ matchesBits (fanEdges a b z) (fanBits o z) w)
    have hA : eventCount p = A := by simp [p,eventCount,A,full]
    have mult : D*C = A := by
      simpa [D,C,fanEdges,hA] using count
    have sum : B+C = A := by
      have split := event_split p (matchesBits (fanEdges a b z) (fanBits o z))
      have beq : B = eventCount (fun w => p w ∧
          ¬ matchesBits (fanEdges a b z) (fanBits o z) w) := by
        unfold B full eventCount
        congr 1
        funext w
        simp [p,hasFan]
        grind
      rw [beq,Nat.add_comm,← hA]
      exact split
    have pos : 0 < D := Nat.two_pow_pos _
    have step : D*B = (D-1)*A := by
      have tmp := congrArg (fun t => D*t) sum
      rw [Nat.mul_add,mult] at tmp
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    change D^(z::s).length * B = (D-1)^(z::s).length * wordCount n
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,step,Nat.pow_succ,
      ← Nat.mul_assoc,Nat.mul_comm (D^s.length),Nat.mul_assoc,ih nd ds]
    ac_rfl

def fanExtension (R : Fin n → Fin n → Prop) (d m : Nat) :=
  ∀ a : VertexSet n, a.length = d → ∀ b : VertexSet n, b.length = m →
    a.Nodup → b.Nodup → a ⊆ b → ∀ o : Fin n → Prop,
      ∃ z, z ∉ b ∧ (∀ x ∈ a, R x z) ∧ ∀ x ∈ b, R z x ↔ o x

theorem fan_extension_count (n d m : Nat) :
    (2^(d+m))^(n-m) * fairFailures (fun _ R => fanExtension R d m) n ≤
      n^(d+m) * (2^m * ((2^(d+m)-1)^(n-m) * wordCount n)) := by
  rw [Nat.pow_add n,Nat.mul_assoc (n^d)]
  unfold fairFailures fanExtension
  apply bad_count_lists
  intro a la
  apply bad_count_lists
  intro b lb
  by_cases ok : a.Nodup ∧ b.Nodup ∧ a ⊆ b
  · obtain ⟨ha,hb,sub⟩ := ok
    obtain ⟨s,hs,ls,mem⟩ := complement_list b hb
    have h := bad_count_universal (hasFan a b s) (List.finRange (wordCount n))
      (bitChoices b) ((2^(d+m))^(n-m)) ((2^(d+m)-1)^(n-m)*wordCount n) (by
        intro i
        have c := no_fan_count a b s i ha hb sub hs (fun x hx => (mem x).mp hx)
        rw [ls,la,lb] at c
        exact Nat.le_of_eq c)
    rw [bit_choices_length,lb] at h
    apply Nat.le_trans _ h
    apply Nat.mul_le_mul_left
    apply bad_count_mono
    intro w all _ _ _ o
    obtain ⟨o',ho,eq⟩ := bit_choices_cover b o
    obtain ⟨z,hz,found⟩ := all o' ho
    have out := (mem z).mp hz
    refine ⟨z,out,?_,?_⟩
    · intro x hx
      exact (found (x,z) (fan_edges_mem.mpr (Or.inl ⟨hx,rfl⟩))).mpr
        (fun e => False.elim (out (e ▸ sub hx)))
    intro x hx
    simpa [fanBits,eq x hx] using found (z,x) (fan_edges_mem.mpr (Or.inr ⟨rfl,hx⟩))
  · have zero := event_none (n := n) (p := fun w =>
        ¬ (a.Nodup → b.Nodup → a ⊆ b → ∀ o : Fin n → Prop,
        ∃ z, z ∉ b ∧ (∀ x ∈ a, fairRows n w x z) ∧ ∀ x ∈ b, fairRows n w z x ↔ o x))
        (fun _ h => h (fun ha hb sub => False.elim (ok ⟨ha,hb,sub⟩)))
    simp only [eventCount,Classical.not_not] at zero
    rw [zero,Nat.mul_zero]
    exact Nat.zero_le _

def clearBlocks (R : Fin n → Fin n → Prop) (r : Nat) :=
  ∀ a : VertexSet n, a.length = r → ∀ b : VertexSet n, b.length = r →
    a.Nodup → b.Nodup → ¬ blank R a b

theorem blank_block_count (n r : Nat) :
    2^(r*r) * eventCount (n := n) (fun w =>
      ∃ a : VertexSet n, a.length = r ∧ ∃ b : VertexSet n, b.length = r ∧
        a.Nodup ∧ b.Nodup ∧ blank (fairRows n w) a b) ≤ n^(r+r)*wordCount n := by
  rw [Nat.pow_add n,Nat.mul_assoc (n^r)]
  apply list_event_bound
  intro a la
  apply list_event_bound
  intro b lb
  by_cases ok : a.Nodup ∧ b.Nodup
  · have c := absent_count _ (grid_nodup ok.1 ok.2)
    rw [grid_length,la,lb] at c
    rw [← c]
    apply Nat.mul_le_mul_left
    exact event_mono (fun w h => (blank_iff _ _ w).mp h.2.2)
  rw [event_none (by grind),Nat.mul_zero]
  exact Nat.zero_le _

def blockWidth (n : Nat) := 2*(n.log2+1)+1

theorem block_width_rate (n : Nat) :
    2^n.log2 * fairFailures (fun _ R => clearBlocks R (blockWidth n)) n ≤ wordCount n := by
  let l := n.log2
  let r := blockWidth n
  have room : (l+1)*(r+r)+l ≤ r*r := by
    have e : r*r = (l+1)*(r+r)+r := by
      calc
        _ = (2*(l+1)+1)*r := rfl
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (l+1),Nat.two_mul,Nat.add_mul]
    rw [e]
    unfold r blockWidth l
    omega
  apply Nat.le_trans _ (scaled_union _ (blank_block_count n r)
    (Nat.le_of_lt Nat.lt_log2_self) room)
  apply Nat.mul_le_mul_left
  apply bad_count_mono
  intro w good a la b lb ha hb blank
  exact good ⟨a,la,b,lb,ha,hb,blank⟩

def fanWidth (d n : Nat) := n.log2 - 2*n.log2.log2 - 6 - d

theorem fan_rate {n l d m : Nat} (hi : n ≤ 2^(l+1))
    (room : 2^(d+m)*((l+1)*(d+m)+m+l) ≤ n-m) :
    2^l * fairFailures (fun _ R => fanExtension R d m) n ≤ wordCount n := by
  let D := 2^(d+m)
  let r := n-m
  have h := fair_blocks D ((l+1)*(d+m)+m+l) r (Nat.two_pow_pos _) room
  have a := Nat.pow_le_pow_left hi (d+m)
  rw [← Nat.pow_mul] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) (show 0 < D from Nat.two_pow_pos _))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (fan_extension_count n d m))
  calc
    _ = (n^(d+m)*2^m*2^l*(D-1)^r)*wordCount n := by unfold D r; ac_rfl
    _ ≤ (2^((l+1)*(d+m))*2^m*2^l*(D-1)^r)*wordCount n := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_right _ a
    _ ≤ _ := by rw [← Nat.pow_add,← Nat.pow_add]; exact Nat.mul_le_mul_right _ h

theorem fan_room {l d m : Nat} (pos : 0 < l) (eq : d+m+2*l.log2+6 = l) :
    2^(d+m)*((l+1)*(d+m)+m+l)+m ≤ 2^l := by
  have small := Nat.mul_le_mul_left (l+1) (show d+m ≤ l by omega)
  rw [Nat.add_mul l 1 l,Nat.one_mul] at small
  have sq := Nat.mul_le_mul_left l (show 1 ≤ l by omega)
  rw [Nat.mul_one] at sq
  have high := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n := l)))
    (Nat.le_of_lt (Nat.lt_log2_self (n := l)))
  rw [← Nat.pow_add,show l.log2+1+(l.log2+1) = 2*l.log2+2 by omega] at high
  have lim : (l+1)*(d+m)+m+l+m ≤ 2^(2*l.log2+6) := by
    rw [show 2*l.log2+6 = (2*l.log2+2)+4 by omega,Nat.pow_add _ _ 4]
    omega
  have h := Nat.mul_le_mul_left (2^(d+m)) lim
  rw [Nat.mul_add,← Nat.pow_add,← Nat.add_assoc,eq] at h
  have pad := Nat.mul_le_mul_right m (show 1 ≤ 2^(d+m) from Nat.two_pow_pos _)
  rw [Nat.one_mul] at pad
  omega

def logRegular (d : Nat) : LabelledEvent :=
  fun n R => 2*d ≤ fanWidth d n ∧ fanWidth d n ≤ n ∧
    fanExtension R d (fanWidth d n) ∧ clearBlocks R (blockWidth n)

theorem fair_log_regular (d : Nat) : fairLimit (logRegular d) := by
  intro k _
  refine ⟨2^(2^(10+3*d+2*k)),?_⟩
  intro n hn
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have lo := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have lpos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo
  have ht := (Nat.le_log2 (by omega : n.log2 ≠ 0)).mpr lo
  let t := n.log2.log2
  have hs := Nat.le_trans (square_le_power t (by unfold t; omega))
    ((Nat.le_log2 (by omega : n.log2 ≠ 0)).mp (Nat.le_refl _))
  have hp := Nat.mul_le_mul_right t (show 4 ≤ t by unfold t; omega)
  have ll := (Nat.le_log2 (by omega : n ≠ 0)).mp (Nat.le_refl _)
  have enough : 3*d+2*t+6 ≤ n.log2 := by unfold t at *; omega
  let m := fanWidth d n
  have eq : d+m+2*n.log2.log2+6 = n.log2 := by unfold m fanWidth; unfold t at *; omega
  have space := Nat.le_trans (fan_room lpos eq) ll
  have lower : 2*d ≤ m := by unfold t at *; omega
  have upper : m ≤ n := by omega
  have fa := fan_rate (d := d) (m := m) (Nat.le_of_lt (Nat.lt_log2_self (n := n))) (by omega)
  have bl := block_width_rate n
  have plus : fairFailures (logRegular d) n ≤
      fairFailures (fun _ R => fanExtension R d m) n +
      fairFailures (fun _ R => clearBlocks R (blockWidth n)) n := by
    apply Nat.le_trans _ (bad_count_union _ _ _)
    exact bad_count_mono (fun _ h => ⟨lower,upper,h⟩) _
  have rate := Nat.mul_le_mul_left (2^n.log2) plus
  rw [Nat.mul_add] at rate
  have le : 2^n.log2 * fairFailures (logRegular d) n ≤ 2*wordCount n := by omega
  have strict : 2*k < 2^n.log2 := by
    have := Nat.lt_two_pow_self (n := n.log2)
    unfold t at *
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2^n.log2)
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right strict
    (show 0 < wordCount n from Nat.two_pow_pos _))
  rw [Nat.mul_left_comm,Nat.mul_comm 2 k,Nat.mul_assoc]
  exact Nat.mul_le_mul_left k le

end RandomKripke
