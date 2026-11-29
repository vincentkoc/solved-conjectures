import CunninghamJonesCertifiedParameter
import CunninghamJonesThirteenCertificate

/-! Jones's polynomial conjecture at parameter 13, where the constant is 5462. -/
namespace CunninghamChain
open Polynomial JonesEndpointSearch
open scoped Polynomial

set_option maxRecDepth 16000 in
/-- At every positive degree the predicted degree 13 is the only exception. -/
theorem jones_sixth_parameter_irreducible_iff (j : ℕ) (hj : 0<j) :
    Irreducible ((jonesSumPolynomial 5462 j).map (Int.castRingHom ℚ)) ↔ j≠13 :=
  prime_power_classification_of_reflection (t:=13) (by decide) (by decide)
    (by exact (by norm_num : Nat.Prime 2731).isPrimePow) parameter_thirteen_certificate j hj

#print axioms jones_sixth_parameter_irreducible_iff
end CunninghamChain
