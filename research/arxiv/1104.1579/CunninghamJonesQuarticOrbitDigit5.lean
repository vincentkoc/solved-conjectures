import CunninghamJonesQuarticOrbitCertificates

/-! Return times and excluded scalar hits for negated constant 5. -/
namespace CunninghamChain.JonesQuarticTest

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_0 : ∀ c d : ZMod 7, orbitPass 5 0 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_1 : ∀ c d : ZMod 7, orbitPass 5 1 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_2 : ∀ c d : ZMod 7, orbitPass 5 2 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_3 : ∀ c d : ZMod 7, orbitPass 5 3 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_4 : ∀ c d : ZMod 7, orbitPass 5 4 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_5 : ∀ c d : ZMod 7, orbitPass 5 5 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem orbit_digit_5_6 : ∀ c d : ZMod 7, orbitPass 5 6 c d = true := by
  intro c
  have cs : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cs c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem orbit_digit_5 (b c d : ZMod 7) : orbitPass 5 b c d = true := by
  have cases : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  rcases cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit_digit_5_0 c d
  · exact orbit_digit_5_1 c d
  · exact orbit_digit_5_2 c d
  · exact orbit_digit_5_3 c d
  · exact orbit_digit_5_4 c d
  · exact orbit_digit_5_5 c d
  · exact orbit_digit_5_6 c d

#print axioms orbit_digit_5
end CunninghamChain.JonesQuarticTest
