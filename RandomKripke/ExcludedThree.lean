import RandomKripke.CrossRule

/-! Representatives from three_letter_residual.txt. The proof for the
listed integers is independent of how the list was found. -/
namespace RandomKripke
open ProfileRules

def excludedThree : List Nat :=
  [0x0f1b1d89025b301e,0x0f1b1d89035b3116,0x0f1b1f8b025b301c,0x0f1b1f8b035b3114,
   0x2aae02ef22aa00fe,0x2aae0aef02aa00fe,0x2aaf02ef22ab00be,0x2aaf0aef02ab00be,
   0x2bae0aef22aa007e,0x2bae0aef23a2007e,0x2bae0aef23aa0076,0x2bae0aef23aa007a,
   0x2bae0bcf22aa007e,0x2bae0bef22aa005e,0x2bae0bef23aa0156,0x2baf0aef22ab003e,
   0x2baf0aef23a3003e,0x2baf0aef23ab0036,0x2baf0bcf22ab003e,0x2baf0bef22ab001e,
   0x2baf0bef23ab0116,0x2eae02ef222a00fe,0x2eae02ef262200fe,0x2eae06ef260004fe,
   0x2eae06ef260200fe,0x2eae0aef022a00fe,0x2eae0eef020a00fe,0x2eae0eef04000cfe,
   0x2eae0eef060004fe,0x2eae0eef060200fe,0x2eaf0eef04000cbe,0x2fae0eef222a007e,
   0x2fae0eef232a0076,0x2fae0eef24200c7e,0x2fae0eef25200c76,0x2fae0fcf222a007e,
   0x2fae0fef222a005e,0x2fae0fef232a0156,0x2fae0fef24200d5e,0x2fae0fef25200d56,
   0x2faf0eef222b003e,0x2faf0eef232b0036,0x2faf0eef24200c3e,0x2faf0eef25210c36,
   0x2faf0fcf222b003e,0x2faf0fef222b001e,0x2faf0fef232b0116,0x2faf0fef24200d1e,
   0x2faf0fef25210d16,0x2fba0eaa227b007e,0x2fba0eaa237b0076,0x2fba0eaa24700c7e,
   0x2fba0eaa25710c76,0x2fba0f8a227b007e,0x2fba0faa227b005e,0x2fba0faa227b006e,
   0x2fba0faa237b0156,0x2fba0faa24700d5e,0x2fba0faa25710d56,0x2fbb0eab227b003e,
   0x2fbb0eab237b0036,0x2fbb0eab24700c3e,0x2fbb0eab25710c36,0x2fbb0f8b227b003e,
   0x2fbb0fab227b001e,0x2fbb0fab237b0116,0x2fbb0fab24700d1e,0x2fbb0fab25710d16,
   0x3ebf0222323a00fe,0x3ebf0222363200fe,0x3ebf0226362200fe,0x3ebf022a223a00fe,
   0x3ebf022e222a00fe,0x3ebf022e262200fe,0x3ebf0626360004fe,0x3ebf0626360200fe,
   0x3ebf062e260004fe,0x3ebf062e260200fe,0x3ebf0e2e04000cfe,0x3ebf0e2e060004fe,
   0x3ebf0e2e060200fe,0x3ebf100034303cfe,0x3ebf1000363034fe,0x3ebf1000363230fe,
   0x3ebf1200363210fe,0x3ebf1202363200fe,0x3ebf140034103cfe,0x3ebf1400361034fe,
   0x3ebf140434003cfe,0x3ebf1404360034fe,0x3ebf1600361014fe,0x3ebf1600361210fe,
   0x3ebf1602361200fe,0x3ebf1604360014fe,0x3ebf1606360004fe,0x3ebf1606360200fe,
   0x3fae0e6f322a007e,0x3fae0e6f332a0076,0x3fae0e6f34200c7e,0x3fae0e6f35200c76,
   0x3fae0f6f322a005e,0x3fae0f6f332a0156,0x3fae0f6f34200d5e,0x3fae0f6f35200d56,
   0x3fae1c4c322a307e,0x3fae1c4c332a3176,0x3fae1c4c34203d7e,0x3fae1c4c35203d76,
   0x3fae1d4d322a305e,0x3fae1d4d332a3156,0x3fae1d4d34203d5e,0x3fae1d4d35203d56,
   0x3faf0e6f322b003e,0x3faf0e6f332b0036,0x3faf0e6f34200c3e,0x3faf0e6f35210c36,
   0x3faf0f6f322b001e,0x3faf0f6f332b0116,0x3faf0f6f34200d1e,0x3faf0f6f35210d16,
   0x3faf1c4c322b303e,0x3faf1c4c332b3136,0x3faf1c4c34203d3e,0x3faf1c4c35213d36,
   0x3faf1d4d322b301e,0x3faf1d4d332b3116,0x3faf1d4d34203d1e,0x3faf1d4d35213d16,
   0x6e0446ef660044fe,0x6e044eef44004cfe,0x6e044eef460044fe,0x6e0646ef660004fe,
   0x6e0646ef660200fe,0x6e064eef460004fe,0x6e064eef460200fe,0x6e0c4eef04004cfe,
   0x6e0e4eef020a00fe,0x6e0e4eef04000cfe,0x6e0e4eef060004fe,0x6e0e4eef060200fe,
   0x6f0e4eef620a407e,0x6f0e4eef630a4076,0x6f0e4eef64004c7e,0x6f0e4eef65004c76,
   0x6f0e4fcf620a407e,0x6f0e4fef620a405e,0x6f0e4fef630a4156,0x6f0e4fef64004d5e,
   0x6f0e4fef65004d56,0x6f0f4eaf64004c7e,0x6f0f4eef620b403e,0x6f0f4eef630b4036,
   0x6f0f4eef64004c3e,0x6f0f4eef65014c36,0x6f0f4faf64004d5e,0x6f0f4fcf620b403e,
   0x6f0f4fef620b401e,0x6f0f4fef630b4116,0x6f0f4fef64004d1e,0x6f0f4fef65014d16,
   0x7f2e4e6f722a407e,0x7f2e4e6f732a4076,0x7f2e4e6ff7224476,0x7f2e4f6f722a405e,
   0x7f2e4f6f732a4156,0x7f2e4f6f74204d5e,0x7f2e4f6f75204d56,0x7f2e4f6ff7224556,
   0x7f2e5c4c722a707e,0x7f2e5c4c732a7176,0x7f2e5c4cf7227576,0x7f2e5d4d732a7156,
   0x7f2e5d4d75207d56,0x7f2e5d4df7227556,0x7f2edf4f732a5156,0x7f2edf4f74205d5e,
   0x7f2edf4f75205d56,0x7f2f4f6f732b4116,0x7f2f4f6ff7234516]

set_option maxHeartbeats 8000000 in
theorem excluded_three_check : excludedThree.all excludedRule = true := by decide +kernel

theorem excluded_three_size : excludedThree.length = 179 ∧ excludedThree.Nodup := by decide +kernel

theorem fair_excluded_three :
    fairLimit (fun _ R => ∀ r ∈ excludedThree, ∀ g : Rule 3,
      (∀ M H, g M H → ruleBits r M H) → ¬ ∃ P, satisfies g R P) := by
  apply fairTypical.mono (P := fun _ R => ∀ r, excludedRule r = true → ¬ ∃ P, satisfies (ruleBits r) R P)
    (Q := fun _ R => ∀ r ∈ excludedThree, ∀ g : Rule 3,
      (∀ M H, g M H → ruleBits r M H) → ¬ ∃ P, satisfies g R P) fair_all_excluded
  rintro n R no r hr g sub ⟨P,sat⟩
  exact no r (List.all_eq_true.mp excluded_three_check r hr) ⟨P,fun x => sub _ _ (sat x)⟩

theorem excluded_three_no_image {r : Nat} (member : r ∈ excludedThree) :
    ¬ ruleImage (ruleBits r) := excluded_no_image (List.all_eq_true.mp excluded_three_check r member)

end RandomKripke
