import Erdos478TernaryResidueSquare
import Erdos478TranslatedGapPolynomials

/-! A splitting field of the original falling-factorial gap polynomial
in characteristic three contains a fourth root of unity at the six residues. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial LocalSpacing
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

theorem ternary_gap_splitting_square {k : ℕ} (chosen : ternaryClass k)
    (split : (descPochhammer K k - 1).Splits) : ∃ z : K, z ^ 2 = -1 := by
  have classes := chosen
  unfold ternaryClass at classes
  have pos : 0 < k := by omega
  have degree : (descPochhammer K k - 1).IsMonicOfDegree k := by
    simpa only [translatedGap, Nat.cast_zero, taylor_zero] using translated_degree K 0 pos
  let m := k / 3 - 1
  by_cases first : k % 3 = 1
  · have h : k = 3 * (m + 1) + 1 := by dsimp [m]; omega
    apply first_center_forces_square split degree.monic degree.natDegree_eq h chosen
    rw [h, ternary_first_remainder, ternaryCore]
  · have h : k = 3 * (m + 1) + 2 := by dsimp [m]; omega
    let f : K[X] := taylor (-1 : K) (descPochhammer K k - 1)
    have split' : f.Splits := by
      change ((descPochhammer K k - 1).comp (X + C (-1))).Splits
      exact split.comp_of_natDegree_le_one (natDegree_X_add_C (-1 : K)).le
    have monic : f.Monic := by
      change (taylor (-1 : K) (descPochhammer K k - 1)).leadingCoeff = 1
      rw [leadingCoeff_taylor, degree.monic]
    have dim : f.natDegree = k := (natDegree_taylor _ _).trans degree.natDegree_eq
    apply second_center_forces_square split' monic dim h chosen
    have center : (X + C (-1 : K)) + 1 = X := by simp
    change ((descPochhammer K k - 1).comp (X + C (-1))) = _
    rw [h, ternary_second_remainder]
    simp only [sub_comp, mul_comp, pow_comp, add_comp, X_comp, one_comp, center, ternaryCore]

#print axioms ternary_gap_splitting_square
end
end Erdos478.PrimeLengthSieve
