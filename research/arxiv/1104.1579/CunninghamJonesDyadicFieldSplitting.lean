import CunninghamJonesDyadicPrimeIdeals
import CunninghamJonesFactorRootFields
import CunninghamJonesPrimePowerDegrees

/-! An unconditional two-prime decomposition for all admissible Jones parameters in dyadic degree. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial NumberField
open scoped NumberField Polynomial
noncomputable section

theorem odd_parameter_dyadic_prime_type {t h : ℕ} (ht : 3≤t) (odd : Odd t) (hh : 0<h) :
    let F := jonesSumPolynomial (jonesConstant t) (2^h)
    letI : Fact (Irreducible (F.map (Int.castRingHom ℚ))) := ⟨jones_dyadic_degree_irreducible ht odd h⟩
    dyadicPrimeType (AdjoinRoot (F.map (Int.castRingHom ℚ))) h := by
  let F := jonesSumPolynomial (jonesConstant t) (2^h)
  letI : Fact (Irreducible (F.map (Int.castRingHom ℚ))) := ⟨jones_dyadic_degree_irreducible ht odd h⟩
  have fm : F.Monic := (jonesSumPolynomial_shape _ _).2 (by positivity)
  let θ := globalIntegerRoot F fm
  let pb := AdjoinRoot.powerBasis (fm.map (Int.castRingHom ℚ)).ne_zero
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four odd
  apply dyadic_degree_prime_type pb θ rfl a hh
  exact (integer_root_minpoly F fm).trans (congrArg (fun m => jonesSumPolynomial m (2^h)) ha)

#print axioms odd_parameter_dyadic_prime_type
end
end CunninghamChain.JonesFactorCounting
