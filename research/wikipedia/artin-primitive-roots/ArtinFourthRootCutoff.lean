import ArtinFinitePrimeProducts

/-! A fourth-root level of distribution suffices for every fixed truncated local mean. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def cutoff (X : ℕ) : ℕ := ⌊(X:ℝ)^(1/4:ℝ)⌋₊

theorem cutoff_tendsto : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem cutoff_fourth (X : ℕ) : X < (cutoff X+1)^4 := by
  have h : (X:ℝ)^(1/4:ℝ) < ((cutoff X:ℝ)+1) := Nat.lt_floor_add_one _
  have pw := pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X)] at pw
  norm_num at pw
  exact_mod_cast pw

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.cutoff_tendsto
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.cutoff_fourth

end ArtinPrimitiveRootsConjecture.TranslatedVariance
