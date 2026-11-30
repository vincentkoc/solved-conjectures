import CunninghamJonesDyadicCoefficientLifts
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Every root of a monic integral dyadic polynomial lies in the closed unit ball. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem integral_equation_norm {F : DyadicPolynomial} (fm : F.Monic) {z : Dyadic}
    (van : dyadicEval z F=0) : ‖z‖≤1 := by
  let V := (PadicAlgCl.valued 2).v.valuationSubring
  have inside (b : ℤ_[2]) : closureMap b∈V := by
    change ‖closureMap b‖₊≤1
    exact_mod_cast (norm_closureMap b).le.trans (PadicInt.norm_le_one _)
  let f : ℤ_[2] →+* V := closureMap.codRestrict V.toSubring inside
  have hz : IsIntegral V z := by
    refine ⟨F.map f,fm.map _,?_⟩
    rw [eval₂_map]
    exact van
  have mem : z∈V := (Subring.isIntegrallyClosed_iff.mp (inferInstance : IsIntegrallyClosed V)) hz
  exact_mod_cast (show ‖z‖₊≤1 from mem)

#print axioms integral_equation_norm
end
end CunninghamChain.JonesFactorCounting
