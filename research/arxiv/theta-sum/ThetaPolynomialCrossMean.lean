import ThetaConductorPolynomials
import ThetaAmplitudeGaussModel

/-! Fixed sesquilinear character polynomial means stabilize exactly at large prime levels. -/
namespace Arxiv.«2501.03234».ThetaPolynomialCrossMean
open Finset Filter Complex DirichletCharacter ThetaConductorPolynomials ThetaPrimitiveMomentLower
open ThetaAmplitudeGaussModel
open scoped ComplexConjugate
noncomputable section

private def num (i j : Index) := (i.1:ℕ)*(j.2:ℕ)
def diagonal (P Q : Poly) : ℂ := ∑ i∈P.coeff.support,∑ j∈Q.coeff.support,
  if num i j=num j i then P.coeff i*conj (Q.coeff j) else 0

theorem stable (P Q : Poly) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    2*(∑ χ∈good p,eval χ P*conj (eval χ Q))=(p.totient:ℂ)*diagonal P Q := by
  classical
  let s := P.coeff.support
  let t := Q.coeff.support
  let B := ∑ i∈s,∑ j∈t,(num i j+num j i)
  filter_upwards [eventually_gt_atTop B] with p hp
  intro inst
  have h (i) (hi : i∈s) (j) (hj : j∈t) : num i j+num j i < p :=
    lt_of_le_of_lt ((single_le_sum (f:=fun j => num i j+num j i) (fun _ _ => Nat.zero_le _) hj).trans
      (single_le_sum (f:=fun i => ∑ j∈t,(num i j+num j i)) (fun _ _ => Nat.zero_le _) hi)) hp
  have ex (χ : DirichletCharacter ℂ p) :
      eval χ P*conj (eval χ Q)=∑ i∈s,∑ j∈t,(P.coeff i*conj (Q.coeff j))*(monomial χ i*conj (monomial χ j)) := by
    rw [expansion,expansion,map_sum,sum_mul]
    apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;rw [map_mul];ring
  simp_rw [ex]
  rw [sum_comm]
  simp only [diagonal,mul_sum]
  apply sum_congr rfl;intro i hi
  rw [sum_comm]
  apply sum_congr rfl;intro j hj
  have C : 2*(∑ χ∈good p,monomial χ i*conj (monomial χ j))=
      if num i j=num j i then (p.totient:ℂ) else 0 := ThetaConductorPolynomials.correlation i j (h i hi j hj)
  rw [←mul_sum,←mul_sum,mul_left_comm,C]
  split_ifs <;> ring

theorem bound {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (P : Poly) : ‖eval χ P‖ ≤ size P := by
  rw [expansion];apply (norm_sum_le ..).trans
  apply sum_le_sum;intro i _
  rw [norm_mul];apply mul_le_of_le_one_right (norm_nonneg _)
  change ‖χ _*conj (χ _)‖ ≤ 1
  rw [norm_mul,norm_conj]
  simpa only [one_mul] using mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one

#print axioms stable
#print axioms bound
end
end Arxiv.«2501.03234».ThetaPolynomialCrossMean
