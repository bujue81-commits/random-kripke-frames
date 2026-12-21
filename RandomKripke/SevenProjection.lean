import RandomKripke.CrossRule

/-! The nested seven-row table forces one point of D and either one
or two points of T. Only exterior rows hit by A are tested. -/
namespace RandomKripke
open ProfileRules

abbrev nestedSeven := ruleBits 0x0181004100000090

def nestedFacts (M H : Mask 3) :=
  (M 0 → M 1) ∧ (M 1 → M 2) ∧ (M 0 → ¬ H 2) ∧
  (M 1 → ¬ H 0 → ¬ H 2) ∧
  (M 2 → ¬ M 1 → ¬ H 0 ∧ (H 2 → H 1)) ∧
  (¬ M 2 → H 2 ∧ (¬ H 0 → ¬ H 1))

set_option maxHeartbeats 3000000 in
theorem nested_facts {M H : Mask 3} (row : nestedSeven M H) : nestedFacts M H := by
  have check : ∀ u v : Fin 8, Nat.testBit 0x0181004100000090 (8*u.val+v.val) = true →
      nestedFacts (digitBit u) (digitBit v) := by
    simp only [nestedFacts]
    decide
  obtain ⟨u,v,a,b,c⟩ := row
  rw [funext (fun i => propext (a i)),funext (fun i => propext (b i))]
  exact check u v c

variable {n : Nat} {R : Fin n → Fin n → Prop} {P : Fin 3 → Fin n → Prop}

-- K consists of the rows missing C. If every T-row also belongs to K,
-- every other row hits K, which would give a kernel.
theorem nested_marks (z : Fin n) (no : ¬ missedCycle R 1)
    (f : satisfies nestedFacts R P) :
    ∃ t v, (P 2 t ∧ ¬ P 1 t) ∧ P 1 v ∧ ¬ P 0 v ∧ R t v := by
  apply Classical.byContradiction
  intro bad
  let K := fun x => ¬ reaches R (P 2) x
  have sub (x) (k : K x) : P 2 x :=
    Classical.byContradiction (fun h => k ((f x).2.2.2.2.2 h).1)
  have incl (x) (a : P 0 x) : K x := (f x).2.2.1 a
  have small (x) (t : P 2 x) (b : ¬ P 1 x) : K x := by
    intro h
    obtain ⟨miss,hit⟩ := (f x).2.2.2.2.1 t b
    obtain ⟨v,e,p⟩ := hit h
    exact bad ⟨x,v,⟨t,b⟩,p,fun a => miss ⟨v,e,a⟩,e⟩
  have eq (x) : K x ↔ ¬ reaches R K x := by
    refine ⟨fun k ⟨y,e,h⟩ => k ⟨y,e,sub y h⟩,?_⟩
    intro miss
    have zero : ¬ reaches R (P 0) x := fun ⟨y,e,p⟩ => miss ⟨y,e,incl y p⟩
    by_cases b : P 1 x
    · exact (f x).2.2.2.1 b zero
    by_cases c : P 2 x
    · exact small x c b
    rintro ⟨y,e,p⟩
    exact miss ⟨y,e,small y p (fun b' => ((f x).2.2.2.2.2 c).2 zero ⟨y,e,b'⟩)⟩
  have nonempty : ∃ y, K y := by
    apply Classical.byContradiction
    intro empty
    exact empty ⟨z,(eq z).mpr (fun ⟨y,_,h⟩ => empty ⟨y,h⟩)⟩
  exact no ⟨fun _ => K,fun _ => nonempty,
    fun i j ne => False.elim (ne (Subsingleton.elim i j)),fun _ x => eq x⟩

def sevenProjection (R : Fin n → Fin n → Prop) (A : Fin n → Prop)
    (v : Fin n) (T : VertexSet n) :=
  fanWidth 1 n ≤ (pointsOf A).length + 1 ∧ ¬ A v ∧
  T.Nodup ∧ (T.length = 1 ∨ T.length = 2) ∧
  (∀ t ∈ T, ¬ A t ∧ t ≠ v ∧ ¬ reaches R A t) ∧
  (∀ x, A x → ¬ reaches R A x ∧ ¬ R x v ∧ ∀ t ∈ T, ¬ R x t) ∧
  ∀ w, (∃ x, A x ∧ R x w) → ¬ reaches R A w →
    ¬ R w v ∧ (T.length = 1 → ∃ t ∈ T, R w t)

theorem nested_projection (reg : logRegular 1 n R) (no : ¬ missedCycle R 1)
    (sat : satisfies nestedSeven R P) : ∃ v T, sevenProjection R (P 0) v T := by
  have f : satisfies nestedFacts R P := fun x => nested_facts (sat x)
  have pos : 0 < n := by have := reg.1; have := reg.2.1; omega
  obtain ⟨t,v,ht,bv,av,_⟩ := nested_marks ⟨0,pos⟩ no f
  have ax (x) (a : P 0 x) : P 2 x := (f x).2.1 ((f x).1 a)
  have fromA (w) (h : ∃ x, P 0 x ∧ R x w) : ¬ P 2 w := by
    obtain ⟨x,a,e⟩ := h
    exact fun c => (f x).2.2.1 a ⟨w,e,c⟩
  have low : fanWidth 1 n ≤ (pointsOf (P 0)).length + 1 := by
    apply Nat.le_of_not_gt
    intro small
    have mid (x) (off : ¬ reaches R (P 2) x) : False := by
      obtain ⟨z,_,inz,out⟩ := fan_request reg.2.2.1 reg.2.1 [x] (v::pointsOf (P 0))
        (by simp) (by simp; omega) (fun y => y = v)
      have miss : ¬ reaches R (P 0) z := by
        rintro ⟨y,e,p⟩
        have eq := (out y (List.mem_cons_of_mem _ (points_mem.mpr p))).mp e
        exact av (eq ▸ p)
      exact ((f z).2.2.2.2.2 (fun p => off ⟨z,inz x (by simp),p⟩)).2 miss
        ⟨v,(out v (by simp)).mpr rfl,bv⟩
    apply mid v
    apply (f v).2.2.2.1 bv
    rintro ⟨x,_,a⟩
    exact mid x ((f x).2.2.1 a)
  let U := fun y => P 2 y ∧ ¬ P 1 y
  have choose : ∃ T : VertexSet n, T.Nodup ∧ (T.length = 1 ∨ T.length = 2) ∧
      (∀ y ∈ T, U y) ∧ (T.length = 1 → ∀ y, U y → y ∈ T) := by
    by_cases h : ∃ y, U y ∧ y ≠ t
    · obtain ⟨y,p,ne⟩ := h
      exact ⟨[y,t],by simp [ne],by simp,by simp [p,show U t from ht],by simp⟩
    refine ⟨[t],by simp,by simp,by simp [show U t from ht],?_⟩
    intro _ y p
    exact List.mem_singleton.mpr (Classical.byContradiction (fun ne => h ⟨y,p,ne⟩))
  obtain ⟨T,nd,len,mem,full⟩ := choose
  refine ⟨v,T,low,av,nd,len,?_,?_,?_⟩
  · intro y hy
    obtain ⟨c,b⟩ := mem y hy
    exact ⟨fun a => b ((f y).1 a),fun e => b (e.symm ▸ bv),((f y).2.2.2.2.1 c b).1⟩
  · intro x a
    have off := (f x).2.2.1 a
    exact ⟨fun ⟨y,e,p⟩ => off ⟨y,e,ax y p⟩,fun e => off ⟨v,e,(f v).2.1 bv⟩,
      fun y hy e => off ⟨y,e,(mem y hy).1⟩⟩
  intro w inc miss
  obtain ⟨⟨y,e,c⟩,off⟩ := (f w).2.2.2.2.2 (fromA w inc)
  exact ⟨fun r => off miss ⟨v,r,bv⟩,fun one =>
    ⟨y,full one y ⟨c,fun b => off miss ⟨y,e,b⟩⟩,e⟩⟩

theorem fair_seven_projection :
    fairLimit (fun _ R => ∀ P, satisfies (ruleBits 0x2faf0e6f04000cbe) R P →
      ∃ v T, sevenProjection R (P 0) v T) := by
  have check := List.all_eq_true.mp eight_reductions_check
    (0x2faf0e6f04000cbe,0x0181004100000090) (by decide)
  apply fairTypical.mono (P := fun n R => pruneRegular n R ∧ logRegular 1 n R)
    (Q := fun _ R => ∀ P, satisfies (ruleBits 0x2faf0e6f04000cbe) R P →
      ∃ v T, sevenProjection R (P 0) v T)
    (fairTypical.meet (P := pruneRegular) (Q := logRegular 1) fair_prune_regular (fair_log_regular 1))
  intro _ _ h _ sat
  exact nested_projection h.2 h.1.2.1 ((prune_iff h.1 check).mp sat)

end RandomKripke
