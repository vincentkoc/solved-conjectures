import CunninghamJonesQuarticOrbitCertificates

/-! Return times and excluded scalar hits for negated constant 1. -/
namespace CunninghamChain.JonesQuarticTest

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_0 : ∀ c d : ZMod 7, orbitPass 1 0 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_1 : ∀ c d : ZMod 7, orbitPass 1 1 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_2 : ∀ c d : ZMod 7, orbitPass 1 2 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_3 : ∀ c d : ZMod 7, orbitPass 1 3 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_4 : ∀ c d : ZMod 7, orbitPass 1 4 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_5 : ∀ c d : ZMod 7, orbitPass 1 5 c d = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_1_6 : ∀ c d : ZMod 7, orbitPass 1 6 c d = true := by
  decide +kernel

theorem orbit_digit_1 (b c d : ZMod 7) : orbitPass 1 b c d = true := by
  have cases : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit_digit_1_0 c d
  · exact orbit_digit_1_1 c d
  · exact orbit_digit_1_2 c d
  · exact orbit_digit_1_3 c d
  · exact orbit_digit_1_4 c d
  · exact orbit_digit_1_5 c d
  · exact orbit_digit_1_6 c d

#print axioms orbit_digit_1
end CunninghamChain.JonesQuarticTest
