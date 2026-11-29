import Green33PolynomialDivisorCriterion
import Green33PerturbedPolynomialPrimeWindows

/-! Unrestricted bounded-deficit ordinary bases on polynomial-square sequences,
with uniformity in the starting point of the root-index interval. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial Green33AbelianDefect
open scoped Classical Topology

/-- An arbitrary nonconstant polynomial budget is sparse whenever its
distance from a positive multiple of a polynomial square is little-o of
the polynomial root scale. The witness order is unrestricted. -/
theorem perturbed_polynomial_density (A P:ℕ[X]) (ad:0<A.natDegree) (pd:0<P.natDegree) (a H:ℕ) (ap:0<a)
    (D:ℕ→ℕ) (upper:∀ n,A.eval n≤a*(P.eval n)^2+D n) (lower:∀ n,a*(P.eval n)^2≤A.eval n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0)) :
    zeroDensity (fun H n=>occurs H (A.eval n)) H := by
  apply (polynomial_divisor_criterion A ad H).mpr
  refine ⟨2,?_⟩
  intro p _ prime odd b
  have grows:Tendsto (fun V:ℕ=>V^P.natDegree) atTop atTop:=
    tendsto_atTop_mono (fun V=>Nat.le_self_pow pd.ne' V) tendsto_id
  have real:Tendsto (fun V:ℕ=>(V:ℝ)^P.natDegree) atTop atTop:=by
    simpa only [Function.comp_def,Nat.cast_pow] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grows
  exact perturbed_prime_density P pd a ap A.eval D upper lower tiny prime odd (fun _=>H) b (real.const_div_atTop _)

/-- Every nonconstant polynomial with natural coefficients and positive
squareclass multiplier gives a sparse sequence of admissible root indices,
allowing all finite abelian witness groups of arbitrary order. -/
theorem polynomial_square_density (P:ℕ[X]) (degree:0<P.natDegree) (a H:ℕ) (ap:0<a) :
    zeroDensity (fun H n=>occurs H (a*(P.eval n)^2)) H := by
  let A:ℕ[X]:=C a*P^2
  have deg:0<A.natDegree:=by dsimp [A];rw [natDegree_C_mul ap.ne',natDegree_pow];omega
  have same (n:ℕ):A.eval n=a*(P.eval n)^2:=by simp [A]
  have rare:=perturbed_polynomial_density A P deg degree a H ap (fun _=>0) (by simp [same]) (by simp [same])
    (by simp)
  simpa only [same] using rare

#print axioms perturbed_polynomial_density
#print axioms polynomial_square_density
end Green33PolynomialBudgets
