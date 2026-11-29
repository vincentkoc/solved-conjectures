import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! Recover the product of the frequencies from two Hankel determinants in the value field. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Matrix Finset
noncomputable section
variable {K L : Type*} [Field K] [Field L]

private def hankel (u : ℕ → K) (k n : ℕ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of (fun i j => u (n+i.val+j.val))

private theorem hankel_product {k : ℕ} (a c : Fin k → L) (n : ℕ) :
    (hankel (fun d => ∑ i, c i*a i^d) k n).det =
      (vandermonde a).det^2*(∏ i, c i)*(∏ i, a i)^n := by
  let V := vandermonde a
  have factor : hankel (fun d => ∑ i, c i*a i^d) k n =
      V.transpose * diagonal (fun i => c i*a i^n) * V := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hankel,of_apply,Matrix.mul_diagonal,Matrix.transpose_apply,V,vandermonde_apply,pow_add]
    apply sum_congr rfl
    intro x _
    ring
  rw [factor,det_mul,det_mul,det_diagonal,det_transpose,prod_mul_distrib,←prod_pow]
  dsimp [V]
  ring

/-- If a scalar exponential sum takes values in a subfield, the product of all
its distinct frequencies lies in the subfield. -/
theorem product_frequencies_in_range (ι : K →+* L) {k : ℕ} (a c : Fin k → L)
    (inj : Function.Injective a) (active : ∀ i, c i≠0) (f : ℕ → K)
    (eq : ∀ n, ι (f n)=∑ i, c i*a i^n) : ∃ z : K, ι z=∏ i, a i := by
  classical
  have compute (n : ℕ) : ι (hankel f k n).det =
      (vandermonde a).det^2*(∏ i, c i)*(∏ i, a i)^n := by
    rw [ι.map_det]
    convert hankel_product a c n using 2
    ext i j
    exact eq _
  have dn : ι (hankel f k 0).det ≠ 0 := by
    rw [compute,pow_zero,mul_one]
    exact mul_ne_zero (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr inj))
      (prod_ne_zero_iff.mpr (fun i _ => active i))
  refine ⟨(hankel f k 1).det / (hankel f k 0).det,?_⟩
  rw [map_div₀,div_eq_iff dn,compute,compute,pow_one,pow_zero]
  ring

#print axioms product_frequencies_in_range
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
