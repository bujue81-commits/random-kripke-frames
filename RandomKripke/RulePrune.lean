import RandomKripke.LooseCycleLimit
import RandomKripke.ShadowEight

/-! A necessary finite test for any three-letter rule.
Each 64-bit constant selects rows in the same order as ruleBits.
The semantic lemmas below check the tables in the kernel. -/
namespace RandomKripke
open ProfileRules

abbrev digitBit (w : Fin 8) (i : Fin 3) := w.val.testBit i.val = true
abbrev ruleIndex (m h : Fin 8) := 8*m.val+h.val

def totalFilter (x : Fin 8) : Nat :=
  [0x0000000000000001,0x0000000000000303,
   0x0000000000050005,0x000000000f0f0f0f,
   0x0000001100000011,0x0000333300003333,
   0x0055005500550055,0xffffffffffffffff][x.val]'(by simp)

def centreFilter (x : Fin 8) : Nat :=
  [0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,
   0xcccccccccccccccc,0x8888888888888888,
   0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,
   0xc0c0c0c0c0c0c0c0,0x8080808080808080][x.val]'(by simp)

def otherHits (x : Fin 8) : Nat :=
  [0xfefefefefefefefe,0xfdfdfdfdfdfdfdfd,
   0xfbfbfbfbfbfbfbfb,0xf7f7f7f7f7f7f7f7,
   0xefefefefefefefef,0xdfdfdfdfdfdfdfdf,
   0xbfbfbfbfbfbfbfbf,0x7f7f7f7f7f7f7f7f][x.val]'(by simp)

def requiredRows (x : Fin 8) : List Nat :=
  [[],
   [0x000000000000ff00],
   [0x0000000000ff0000],
   [0x00000000ff00ff00,0x00000000ffff0000],
   [0x000000ff00000000],
   [0x0000ff000000ff00,0x0000ffff00000000],
   [0x00ff000000ff0000,0x00ff00ff00000000],
   [0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]][x.val]'(by simp)

def breakKernel (i : Fin 3) : Nat :=
  [0xaa55aa55aa55aa55,0xcccc3333cccc3333,0xf0f0f0f00f0f0f0f][i.val]'(by simp)

def breakPair : Nat := 0xffaacc66ffaacc66

set_option maxHeartbeats 4000000 in
theorem total_filter_bits : ∀ u m h : Fin 8,
    (∀ i, digitBit m i → digitBit u i) → (∀ i, digitBit h i → digitBit u i) →
    (totalFilter u).testBit (ruleIndex m h) = true := by decide

set_option maxHeartbeats 4000000 in
theorem centre_filter_bits : ∀ k m h : Fin 8,
    (∀ i, digitBit k i → digitBit h i) →
    (centreFilter k).testBit (ruleIndex m h) = true := by decide

set_option maxHeartbeats 4000000 in
theorem other_hits_bits : ∀ t m h : Fin 8, t ≠ h →
    (otherHits t).testBit (ruleIndex m h) = true := by decide

set_option maxHeartbeats 4000000 in
theorem required_rows_bits : ∀ t : Fin 8, ∀ b ∈ requiredRows t,
    ∃ i, digitBit t i ∧ ∀ m h : Fin 8, digitBit m i →
      (∀ j, digitBit m j → digitBit t j) → b.testBit (ruleIndex m h) = true := by decide

set_option maxHeartbeats 4000000 in
theorem break_kernel_bits : ∀ (i : Fin 3) (m h : Fin 8),
    (breakKernel i).testBit (ruleIndex m h) = false →
      (digitBit m i ↔ ¬ digitBit h i) := by decide

set_option maxHeartbeats 4000000 in
theorem break_pair_bits : ∀ m h : Fin 8, breakPair.testBit (ruleIndex m h) = false →
    ¬ (digitBit m 0 ∧ digitBit m 1) ∧ (digitBit m 0 → ¬ digitBit h 1) ∧
    (digitBit m 1 → ¬ digitBit h 0) ∧
    (¬ digitBit m 0 → ¬ digitBit m 1 → (digitBit h 0 ↔ digitBit h 1)) := by decide

def trimHit (r : Nat) (h : Fin 8) :=
  if (requiredRows h).all (fun b => (r &&& b) != 0) then r else r &&& otherHits h

def pruneRows (r : Nat) (u k : Fin 8) :=
  let start := r &&& totalFilter u &&& centreFilter k
  let sweep := fun s => ([1,2,3,4,5,6,7] : List (Fin 8)).foldl trimHit s
  sweep (sweep (sweep (sweep start)))

def ruledOut (r : Nat) (u k : Fin 8) :=
  !r.testBit (ruleIndex k u) ||
  (let s := pruneRows r u k
   !s.testBit (ruleIndex k u) ||
   (List.finRange 3).any (fun i => (s &&& breakKernel i) == 0) ||
   (u.val.testBit 0 && u.val.testBit 1 && (s &&& breakPair) == 0))

def excludedRule (r : Nat) :=
  (List.finRange 8).all fun u => (List.finRange 8).all fun k => ruledOut r u k

end RandomKripke
