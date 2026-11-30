import CunninghamJonesLocalStabilizer
import CunninghamJonesComplementaryDyadicFactor
import CunninghamJonesDyadicSpecialization
import CunninghamJonesPrimePowerDegrees

/-! Double transitivity of the global Jones Galois action in positive dyadic degree. -/
namespace CunninghamChain.JonesRootAction
open Polynomial MulAction JonesFactorCounting
noncomputable section

abbrev rationalJones (m n : ℕ) := (jonesSumPolynomial m n).map (Int.castRingHom ℚ)

theorem dyadic_root_action (a : ℕ) {h : ℕ} (hh : 0<h) :
    let f := rationalJones (4*a+2) (2^h)
    IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  let f := rationalJones (4*a+2) (2^h)
  obtain ⟨c,Q,_,qi,_,eq⟩ := dyadic_complement a hh
  have irr : Irreducible f := dyadic_degree_irreducible (by omega) h
  apply double_transitive_of_local_factor (D:=ℚ_[2]) irr c qi
  change ((jonesSumPolynomial (4*a+2) (2^h)).map (Int.castRingHom ℚ)).map _=_
  rw [map_map,show (algebraMap ℚ ℚ_[2]).comp (Int.castRingHom ℚ)=Int.castRingHom ℚ_[2] from Subsingleton.elim _ _]
  exact eq

theorem odd_parameter_root_action {t h : ℕ} (odd : Odd t) (hh : 0<h) :
    let f := rationalJones (jonesConstant t) (2^h)
    IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four odd
  rw [ha]
  exact dyadic_root_action a hh

#print axioms dyadic_root_action
#print axioms odd_parameter_root_action
end
end CunninghamChain.JonesRootAction
