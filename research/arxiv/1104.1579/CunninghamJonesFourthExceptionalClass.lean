import CunninghamJonesFourthReflection
import CunninghamJonesNineCertificate

/-! For the fourth Jones parameter the exceptional degree is the sole
reducible degree outside the residue class minus one modulo thirty. -/
namespace CunninghamChain
open Polynomial JonesEndpointSearch
open scoped Polynomial

theorem jones_fourth_reducible_degree {j : ℕ} (hj : 0<j)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    j=9 ∨ 30∣j+1 := by
  rcases jones_nine_complementary_classes j hj red with cls | h
  · by_contra! no
    exact red (nine_residue_of_reflection parameter_nine_certificate cls no.1)
  · exact Or.inr h

#print axioms jones_fourth_reducible_degree
end CunninghamChain
