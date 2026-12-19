import RandomKripke.CompletionMean

/-! Deterministic image completion. The three-point extension property
provides the two universal target classes uniformly for every placement. -/
namespace RandomKripke
open scoped Classical
variable {n k : Nat}

noncomputable def readyMap (a : TracePlacement n) (w : FairWord n) (z : Fin n) : Fin 5 :=
  if z ∈ a.1 then (if z = a.2 then 2 else 0)
  else if missesRow z a.1 w then 1 else if fairRows n w z a.2 then 4 else 3

theorem ready_image {a : TracePlacement n} {w : FairWord n} (hk : 2 ≤ k)
    (ha : a ∈ tracePlacements n k) (hw : readyPlacement a w)
    (ext : extendsUpTo (fairRows n w) 3) :
    mapsOnto (fairRows n w) markFive (readyMap a w) := by
  obtain ⟨nd,len,hx⟩ := trace_placement_mem ha
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := a.1.erase a.2) (by
    rw [List.length_erase_of_mem hx,len]; omega)
  obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hy
  let R := fairRows n w
  let f := readyMap a w
  have ind (z) (hz : z ∈ a.1) : missesRow z a.1 w := by
    have h := hw.1 z (List.mem_finRange _)
    rwa [traceRow,ite_eq_left hz] at h
  have two (z) : f z = 2 ↔ z = a.2 := by
    by_cases e : z = a.2
    · simp [f,readyMap,e,hx]
    by_cases h : z ∈ a.1 <;> by_cases m : missesRow z a.1 w <;>
      by_cases r : fairRows n w z a.2 <;> simp [f,readyMap,e,h,m,r]
  have zero (z) : f z = 0 ↔ z ∈ a.1 ∧ z ≠ a.2 := by
    by_cases h : z ∈ a.1
    · by_cases e : z = a.2 <;> simp [f,readyMap,h,e,hx]
    by_cases b : missesRow z a.1 w <;> by_cases d : fairRows n w z a.2 <;>
      simp [f,readyMap,h,b,d]
  have one (z) : ∃ u, R z u ∧ f u = 1 := by
    obtain ⟨u,h,b,r⟩ := hw.2 z
    exact ⟨u,r,by simp [f,readyMap,h,b]⟩
  have fresh (z) (b : Prop) : ∃ u, R z u ∧ f u = (if b then 4 else 3) := by
    let l := if z ∈ [a.2,y] then [a.2,y] else [z,a.2,y]
    have hl : l.Nodup ∧ l.length ≤ 3 ∧ z ∈ l ∧ a.2 ∈ l ∧ y ∈ l := by
      unfold l
      split <;> simp_all only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
        List.nodup_nil,List.length_cons,List.length_nil] <;> grind
    obtain ⟨u,_,_,v⟩ := ext l hl.1 hl.2.1 (fun _ => True) (fun t => t = y ∨ b) False
    have edge := (v y hl.2.2.2.2).2.mpr (Or.inl rfl)
    have hit : fairRows n w u a.2 ↔ b := by simpa [Ne.symm ne] using (v a.2 hl.2.2.2.1).2
    have live : ¬ missesRow u a.1 w := fun miss => miss y mem edge
    have out : u ∉ a.1 := fun h => live (ind u h)
    exact ⟨u,(v z hl.2.2.1).1.mpr trivial,by simp [f,readyMap,out,live,hit]⟩
  have three (z) : ∃ u, R z u ∧ f u = 3 := by simpa using fresh z False
  have four (z) : ∃ u, R z u ∧ f u = 4 := by simpa using fresh z True
  have markHit (z) : f z = 4 ↔ R z a.2 := by
    by_cases h : z ∈ a.1
    · have no := ind z h a.2 hx
      simp only [R,f,readyMap,ite_eq_left h,no]
      split <;> decide
    by_cases m : missesRow z a.1 w
    · simp [R,f,readyMap,h,m,m a.2 hx]
    by_cases r : fairRows n w z a.2 <;> simp [R,f,readyMap,h,m,r]
  have coreHit (z) : 3 ≤ (f z).val ↔ ∃ u, R z u ∧ f u = 0 := by
    have live : 3 ≤ (f z).val ↔ ¬ missesRow z a.1 w := by
      by_cases h : z ∈ a.1
      · simp only [f,readyMap,ite_eq_left h,ind z h]
        split <;> decide
      by_cases m : missesRow z a.1 w <;> by_cases r : fairRows n w z a.2 <;>
        simp [f,readyMap,h,m,r] <;> decide
    rw [live]
    constructor
    · intro yes
      have out : z ∉ a.1 := fun h => yes (ind z h)
      have row := hw.1 z (List.mem_finRange _)
      rw [traceRow,ite_eq_right out] at row
      apply Classical.byContradiction
      intro no
      have only (u) (hu : u ∈ a.1) (e : R z u) : u = a.2 :=
        Classical.byContradiction (fun g => no ⟨u,e,(zero u).mpr ⟨hu,g⟩⟩)
      have r : R z a.2 := Classical.byContradiction
        (fun g => yes (fun u hu edge => g (only u hu edge ▸ edge)))
      exact row.1 (fun u hu => ⟨only u hu,fun e => e.symm ▸ r⟩)
    rintro ⟨u,r,e⟩ miss
    exact miss u ((zero u).mp e).1 r
  have all : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  constructor
  · intro i
    rcases all i with rfl|rfl|rfl|rfl|rfl
    · exact ⟨y,(zero y).mpr ⟨mem,ne⟩⟩
    · obtain ⟨u,_,e⟩ := one y; exact ⟨_,e⟩
    · exact ⟨_,(two a.2).mpr rfl⟩
    · obtain ⟨u,_,e⟩ := three y; exact ⟨_,e⟩
    · obtain ⟨u,_,e⟩ := four y; exact ⟨_,e⟩
  intro z i
  change markFive (f z) i ↔ ∃ u, R z u ∧ f u = i
  rcases all i with rfl|rfl|rfl|rfl|rfl
  · simpa [markFive] using coreHit z
  · exact iff_of_true (Or.inl rfl) (one z)
  · simp [markFive,markHit,two]
  · exact iff_of_true (Or.inr (Or.inl rfl)) (three z)
  · exact iff_of_true (Or.inr (Or.inr (Or.inl rfl))) (four z)

end RandomKripke
