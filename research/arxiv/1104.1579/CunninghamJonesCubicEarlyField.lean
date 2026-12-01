import CunninghamJonesProductDegreeUpper
import CunninghamJonesLinearFactors

/-! At the exceptional exponent three, the splitting degree is at most two. -/
namespace CunninghamChain.JonesCubicShifts
open Polynomial JonesJointFields
noncomputable section

def earlyFactor : Fin 2 → ℚ[X] := ![X+C 2,X^2-X+C 3]

theorem early_factorization :
    (jonesSumPolynomial (jonesConstant 3) 3).map (Int.castRingHom ℚ)=∏ i,earlyFactor i := by
  have c : jonesConstant 3=6 := by decide
  rw [c,Fin.prod_univ_two]
  simp [earlyFactor,jonesSumPolynomial,Finset.sum_range_succ,Polynomial.C_ofNat]
  ring

theorem early_degree :
    Module.finrank ℚ ((jonesSumPolynomial (jonesConstant 3) 3).map (Int.castRingHom ℚ)).SplittingField ≤ 2 := by
  rw [early_factorization]
  have b := product_degree_upper earlyFactor Finset.univ
  apply b.trans
  rw [Fin.prod_univ_two]
  have first : (earlyFactor 0).natDegree=1 := by simp [earlyFactor]
  have second : (earlyFactor 1).natDegree=2 := by
    change (X^2-X+C (3:ℚ)).natDegree=2
    compute_degree!
  rw [first,second];decide

#print axioms early_degree
end
end CunninghamChain.JonesCubicShifts
