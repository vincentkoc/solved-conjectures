import CunninghamJonesCofactorDegreeTest
import CunninghamJonesUniversalQuadraticTest

/-! Whole degree slices of Jones's Conjecture 4.1, with no restriction on the odd parameter. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial

theorem all_odd_parameters {q : ℕ} (hp : q.Prime) (qo : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) (good : goodResidue q) {t : ℕ} (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) := by
  apply (irreducible_iff_no_block_divisor (parameter_four odd.pos odd) hp qo ord 1).mpr
  rintro ⟨A,ma,da,dv⟩
  exact jones_no_quadratic odd good ma dv da

theorem published_degree_slice {q : ℕ} (hp : q.Prime) (qo : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) (good : goodResidue q) (k : ℕ) :
    let t := 2*((k+2)/2)+1
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) ↔ 2*q≠t := by
  dsimp only
  exact ⟨fun _ => by omega,fun _ => all_odd_parameters hp qo ord good ⟨_,rfl⟩⟩

#print axioms all_odd_parameters
#print axioms published_degree_slice
end CunninghamChain.JonesDegreeTests
