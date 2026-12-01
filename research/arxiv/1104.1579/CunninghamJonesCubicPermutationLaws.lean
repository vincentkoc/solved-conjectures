import Mathlib

/-! Conjugation by an odd permutation inverts the alternating subgroup on three letters. -/
namespace CunninghamChain.JonesCubicShifts
abbrev S3 := Equiv.Perm (Fin 3)
abbrev parity : S3 →* ℤˣ := Equiv.Perm.sign

set_option maxRecDepth 20000 in
theorem even_commutes : ∀ u v : S3, parity u=1 → parity v=1 → u*v=v*u := by decide +kernel

set_option maxRecDepth 20000 in
theorem odd_inverts : ∀ u v : S3, parity u≠1 → parity v=1 → u*v*u⁻¹=v⁻¹ := by decide +kernel

set_option maxRecDepth 20000 in
theorem nontrivial_even_generates : ∀ v w : S3, parity v=1 → v≠1 → parity w=1 →
    w=1 ∨ w=v ∨ w=v⁻¹ := by decide +kernel

set_option maxRecDepth 20000 in
theorem even_cube : ∀ v : S3, parity v=1 → v^3=1 := by decide +kernel

#print axioms odd_inverts
#print axioms nontrivial_even_generates
end CunninghamChain.JonesCubicShifts
