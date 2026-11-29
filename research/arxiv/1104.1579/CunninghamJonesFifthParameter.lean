import CunninghamJonesCertifiedParameter
import CunninghamJonesElevenCertificate

/-! Jones's polynomial conjecture at parameter 11, where the constant is 1366. -/
namespace CunninghamChain
open Polynomial JonesEndpointSearch
open scoped Polynomial

set_option maxRecDepth 16000 in
/-- At every positive degree the predicted degree 11 is the only exception. -/
theorem jones_fifth_parameter_irreducible_iff (j : ℕ) (hj : 0<j) :
    Irreducible ((jonesSumPolynomial 1366 j).map (Int.castRingHom ℚ)) ↔ j≠11 :=
  prime_power_classification_of_reflection (t:=11) (by decide) (by decide)
    (by exact (by norm_num : Nat.Prime 683).isPrimePow) parameter_eleven_certificate j hj

#print axioms jones_fifth_parameter_irreducible_iff
end CunninghamChain
