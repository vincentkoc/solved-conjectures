import CunninghamJonesQuarticOrbitCertificates

/-! Return times and excluded scalar hits for negated constant 6. -/
namespace CunninghamChain.JonesQuarticTest

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_0 : ∀ c d : ZMod 7, orbitPass 6 0 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_1 : ∀ c d : ZMod 7, orbitPass 6 1 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_2 : ∀ c d : ZMod 7, orbitPass 6 2 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_3 : ∀ c d : ZMod 7, orbitPass 6 3 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_4 : ∀ c d : ZMod 7, orbitPass 6 4 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_5 : ∀ c d : ZMod 7, orbitPass 6 5 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_6_6 : ∀ c d : ZMod 7, orbitPass 6 6 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem orbit_digit_6 (b c d : ZMod 7) : orbitPass 6 b c d = true := by
  have cases : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit_digit_6_0 c d
  · exact orbit_digit_6_1 c d
  · exact orbit_digit_6_2 c d
  · exact orbit_digit_6_3 c d
  · exact orbit_digit_6_4 c d
  · exact orbit_digit_6_5 c d
  · exact orbit_digit_6_6 c d

#print axioms orbit_digit_6
end CunninghamChain.JonesQuarticTest
