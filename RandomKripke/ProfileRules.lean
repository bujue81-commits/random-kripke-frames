import RandomKripke.ProfileSizes

/-! A finite test for local Boolean rules on memberships and hits.
The family of attainable hit masks is closed under unions. Each condition
on the allowed rows is an intersection with a specified set of rows. -/

namespace RandomKripke
namespace ProfileRules

abbrev Mask (d : Nat) := Fin d → Prop
abbrev Rule (d : Nat) := Mask d → Mask d → Prop

variable {d : Nat} {X : Type}

def sub (A B : Mask d) := ∀ i, A i → B i

def satisfies (g : Rule d) (R : X → X → Prop) (P : Fin d → X → Prop) :=
  ∀ x, g (fun i => P i x) (fun i => reaches R (P i) x)

def light (g : Rule d) : LabelledEvent :=
  fun _ R => ∃ P, satisfies g R P ∧ ¬ logMass P

def eligible (g : Rule d) (U : Mask d → Prop) (K M H : Mask d) :=
  U M ∧ U H ∧ sub K H ∧ g M H

/-- Closure includes the empty union. K may be a proper subset of L. -/
def accepts (g : Rule d) :=
  ∃ (U : Mask d → Prop) (L K : Mask d),
    (∀ J, (∀ i, J i → ∃ M, U M ∧ M i ∧ sub M J) → U J) ∧ U L ∧ sub K L ∧
    (∀ J, U J → ∀ i, J i → ∃ M H, eligible g U K M H ∧ M i ∧ sub M J) ∧
    (∀ i, L i → ∃ M H, eligible g U K M H ∧ M i ∧ sub M L ∧ sub L H) ∧
    (∀ J, U J → ∃ M, eligible g U K M (fun i => L i ∨ J i) ∧ sub M K)

end ProfileRules
open ProfileRules
variable {d m n : Nat} {g : Rule d}

theorem accepts_of_compatible {R : Fin n → Fin n → Prop} {P : Fin d → Fin n → Prop}
    {L : Mask d} (sat : satisfies g R P) (ok : compatible R P L) : accepts g := by
  let M (x : Fin n) : Mask d := fun i => P i x
  let H (x : Fin n) : Mask d := fun i => reaches R (P i) x
  let U (J : Mask d) := ∀ i, J i → ∃ x, P i x ∧ sub (M x) J
  let K : Mask d := fun i => L i ∧ ∀ x, H x i
  have row (x) : eligible g U K (M x) (H x) := by
    refine ⟨fun i h => ⟨x,h,fun _ a => a⟩,?_,fun _ h => h.2 x,sat x⟩
    rintro i ⟨y,e,p⟩
    exact ⟨y,p,fun _ a => ⟨y,e,a⟩⟩
  refine ⟨U,L,K,?_,?_,fun _ h => h.1,?_,?_,?_⟩
  · intro J h i hi
    obtain ⟨A,u,ha,s⟩ := h i hi
    obtain ⟨x,p,t⟩ := u i ha
    exact ⟨x,p,fun j b => s j (t j b)⟩
  · intro i hi
    obtain ⟨x,p,s,_⟩ := ok.2 i hi
    exact ⟨x,p,s⟩
  · intro J u i hi
    obtain ⟨x,p,s⟩ := u i hi
    exact ⟨M x,H x,row x,p,s⟩
  · intro i hi
    obtain ⟨x,p,s,t⟩ := ok.2 i hi
    exact ⟨M x,H x,row x,p,s,t⟩
  intro J u
  obtain ⟨x,safe,hit⟩ := ok.1 (fun y => sub (M y) J)
  have eq : H x = fun i => L i ∨ J i := by
    apply funext
    intro i
    apply propext
    apply (hit i).trans
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,s,p⟩
      exact s i p
    intro hi
    obtain ⟨y,p,s⟩ := u i hi
    exact ⟨y,s,p⟩
  exact ⟨M x,eq ▸ row x,safe⟩

theorem enumerate_rule_rows (E : Rule d) :
    ∃ m, m ≤ 4^d ∧ ∃ M H : Fin m → Mask d,
      (∀ x, E (M x) (H x)) ∧ (∀ a b, E a b → ∃ x, M x = a ∧ H x = b) := by
  classical
  let l := bitChoices (List.finRange d)
  have all (p : Mask d) : p ∈ l := by
    obtain ⟨f,h,e⟩ := bit_choices_cover (List.finRange d) p
    have eq : f = p := funext (fun i => propext (e i (List.mem_finRange _)))
    exact eq ▸ h
  let t := (grid l l).filter (fun r => decide (E r.1 r.2))
  have spec (r : Mask d × Mask d) : r ∈ t ↔ E r.1 r.2 := by
    simp [t,grid_mem,all]
  obtain ⟨m,le,f,_,mem⟩ := index_list t
  have len : (grid l l).length = 4^d := by
    simp [l,grid_length,bit_choices_length,← Nat.mul_pow]
  refine ⟨m,Nat.le_trans le (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len)),
    fun x => (f x).1,fun x => (f x).2,fun x => (spec _).mp ((mem _).mpr ⟨x,rfl⟩),?_⟩
  intro a b h
  obtain ⟨x,e⟩ := (mem _).mp ((spec (a,b)).mpr h)
  exact ⟨x,congrArg Prod.fst e,congrArg Prod.snd e⟩

/-- One old point per eligible row. Join a row to every membership
contained in its hits, then use the simultaneous assignment theorem. -/
theorem profile_of_accepts (ok : accepts g) :
    ∃ m, m ≤ 4^d ∧ ∃ (D : Fin m → Fin m → Prop), ∃ P, satisfies g (profileFrame D) P := by
  obtain ⟨U,L,K,closed,_,kl,supply,seeds,safe⟩ := ok
  obtain ⟨m,le,M,H,row,all⟩ := enumerate_rule_rows (eligible g U K)
  let D (x y : Fin m) := sub (M y) (H x)
  let P (i : Fin d) (x : Fin m) := M x i
  have hits (x i) : reaches D (P i) x ↔ H x i := by
    constructor
    · rintro ⟨y,e,p⟩
      exact e _ p
    intro h
    obtain ⟨a,b,e,p,s⟩ := supply (H x) (row x).2.1 i h
    obtain ⟨y,rfl,_⟩ := all a b e
    exact ⟨y,s,p⟩
  have comp : compatible D P L := by
    constructor
    · intro O
      let J : Mask d := fun i => ∃ y, O y ∧ P i y
      have u : U J := by
        apply closed
        rintro i ⟨y,o,p⟩
        exact ⟨M y,(row y).1,p,fun j h => ⟨y,o,h⟩⟩
      obtain ⟨a,e,s⟩ := safe J u
      obtain ⟨x,rfl,eq⟩ := all _ _ e
      refine ⟨x,fun i p => ⟨kl i (s i p),?_⟩,?_⟩
      · exact fun z => (hits z i).mpr ((row z).2.2.1 i (s i p))
      intro i
      rw [hits,eq]
    intro i hi
    obtain ⟨a,b,e,p,s,t⟩ := seeds i hi
    obtain ⟨x,rfl,rfl⟩ := all _ _ e
    exact ⟨x,p,s,fun j h => (hits _ _).mpr (t j h)⟩
  obtain ⟨f,_,pres⟩ := assignment_sufficient comp
  refine ⟨m,le,D,fun i x => P i (f x),?_⟩
  intro x
  have eq : (fun i => reaches (profileFrame D) (fun y => P i (f y)) x) = H (f x) :=
    funext fun i => propext ((pres i x).trans (hits _ _))
  rw [eq]
  exact (row (f x)).2.2.2

theorem light_of_profile_rule {D : Fin m → Fin m → Prop} {Q : Fin d → ProfilePoint m → Prop}
    (sat : satisfies g (profileFrame D) Q) : fairLimit (light g) := by
  apply fairTypical.mono (P := fun n R => spareRegular m d n R ∧ extendsUpTo R (m+1))
    (Q := light g) (fairTypical.meet (P := spareRegular m d) (Q := fun _ R => extendsUpTo R (m+1))
      (fair_spare_regular m d) (fair_signed_extensions _))
  rintro n R ⟨reg,ext⟩
  obtain ⟨e,f,inj,fresh,onto⟩ := profile_image_with_fibres ext D
  let P := fun i x => Q i (f x)
  refine ⟨P,?_,?_⟩
  · intro x
    have eq : (fun i => reaches R (P i) x) = fun i => reaches (profileFrame D) (Q i) (f x) := by
      apply funext
      intro i
      apply propext
      constructor
      · rintro ⟨y,h,p⟩
        exact ⟨f y,(onto.2 _ _).mpr ⟨_,h,rfl⟩,p⟩
      rintro ⟨y,h,p⟩
      obtain ⟨z,e',rfl⟩ := (onto.2 _ _).mp h
      exact ⟨z,e',p⟩
    rw [eq]
    exact sat _
  have le := bounded_old_union inj fresh reg P Q (fun _ _ => Iff.rfl)
  have := reg.1
  unfold logMass
  omega

theorem recurrent_light_rule {D : Fin m → Fin m → Prop} {Q : Fin d → ProfilePoint m → Prop}
    (sat : satisfies g (profileFrame D) Q) : ¬ fairLimit (fun n G => ¬ light g n G) := by
  intro zero
  obtain ⟨_,_,yes,no⟩ := fairTypical.possible (P := fun n G => light g n G ∧ ¬ light g n G)
    (fairTypical.meet (P := light g) (Q := fun n G => ¬ light g n G) (light_of_profile_rule sat) zero)
  exact no yes

theorem light_rule_iff (g : Rule d) :
    (¬ fairLimit (fun n G => ¬ light g n G)) ↔ accepts g := by
  constructor
  · intro recurs
    apply Classical.byContradiction
    intro no
    apply recurs
    apply fairTypical.mono (P := logRegular d) (Q := fun n G => ¬ light g n G) (fair_log_regular d)
    rintro _ _ reg ⟨P,sat,h⟩
    exact no (accepts_of_compatible sat (log_compatible reg P h))
  intro ok
  obtain ⟨_,_,_,_,sat⟩ := profile_of_accepts ok
  exact recurrent_light_rule sat

theorem profile_rule_iff (g : Rule d) :
    (∃ m, ∃ (D : Fin m → Fin m → Prop), ∃ P, satisfies g (profileFrame D) P) ↔ accepts g := by
  constructor
  · rintro ⟨_,_,_,sat⟩
    exact (light_rule_iff g).mp (recurrent_light_rule sat)
  intro ok
  obtain ⟨m,_,D,P,sat⟩ := profile_of_accepts ok
  exact ⟨m,D,P,sat⟩

end RandomKripke
