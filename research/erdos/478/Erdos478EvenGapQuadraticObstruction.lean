import Erdos478EvenGapHalfDegree
import Erdos478EvenGapNormDescent
import Erdos478CoprimeRootFields

/-! A second radicand stays nonsquare in the first even-gap root field. -/
namespace Erdos478.EvenGapPolynomial
open Polynomial IntermediateField Module EvenGapRadicand EvenGapNorm
noncomputable section

attribute [-instance] DivisionRing.toRatAlgebra in
theorem nonsquare_in_gap_field {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {r s : ℕ} (hr : 5≤r) (hs : 5≤s) (odd : Odd r)
    (diff : ¬IsSquare ((radicand r:ℚ)/(radicand s:ℚ)))
    (dim : finrank ℚ E=2*r) {x : E} (hx : aeval x (fullGap r)=0) :
    ¬IsSquare (radicand s:E) := by
  let y := (centered r x)^2
  let k := ℚ⟮y⟯
  let u : k := AdjoinSimple.gen ℚ y
  have pos : 0<r := by omega
  have hy : minpoly ℚ y=half ℚ r := half_minpoly pos hx
  have iy : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  have kd : finrank ℚ k=r := by rw [adjoin.finrank iy,hy,(half_degree ℚ pos).natDegree_eq]
  have rel : finrank k E=2 := by
    have eq := finrank_mul_finrank ℚ k E
    rw [kd,dim] at eq
    exact Nat.eq_of_mul_eq_mul_left pos (eq.trans (Nat.mul_comm 2 r))
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis iy)
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,minpoly_gen,hy,(half_degree ℚ pos).natDegree_eq,
    signed_constant ℚ odd] at hnorm
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  have result := nonsquare_in_quadratic_tower (F:=ℚ) (k:=k) (E:=E) (u:=u) (z:=centered r x)
    (a:=(radicand r:ℚ)) (b:=(radicand s:ℚ)) (kd ▸ odd) rel hnorm rfl
    (fun h => not_square hr (Rat.isSquare_natCast_iff.mp h))
    (fun h => not_square hs (Rat.isSquare_natCast_iff.mp h)) diff
  simpa only [map_natCast] using result

#print axioms nonsquare_in_gap_field
end
end Erdos478.EvenGapPolynomial
