import Green33OddPolynomialPrimeBlocks
import Green33PolynomialBudgetApplications

/-! Fixed-prime and unrestricted window limits on odd-degree size polynomials. -/
namespace Green33PolynomialCurvature
open Finset Polynomial Filter Green33PolynomialBudgets Green33AbelianDefect
open scoped Classical Topology

/-- At any fixed odd prime dividing the witness order, both the size and
deficit may vary on a scale little-o of the critical power. -/
theorem odd_prime_density (A:ℕ[X]) (m:ℕ) (mp:0 < m) (deg:A.natDegree=2*m+1)
    (k D:ℕ→ℕ) (hi:∀ n,k n≤A.eval n+D n) (lo:∀ n,A.eval n≤k n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/(n:ℝ)^m) atTop (𝓝 0)) {p:ℕ} (prime:p.Prime) (odd:Odd p)
    (H b:ℕ→ℕ) (small:Tendsto (fun V:ℕ=>(H V:ℝ)/(V:ℝ)^m) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(hitCount (fun h n=>occursAt h p (k n)) (H V) (b V) V:ℝ)/V) atTop (𝓝 0) :=
  vanishing_from_blocks _ m mp (odd_prime_blocks A m mp deg k D hi lo tiny prime odd) H b small

/-- In every odd degree at least three, unrestricted ordinary abelian basis
budgets of bounded deficit have zero upper Banach density in root indices. -/
theorem odd_polynomial_density (A:ℕ[X]) (m:ℕ) (mp:0 < m) (deg:A.natDegree=2*m+1) (H:ℕ) :
    zeroDensity (fun h n=>occurs h (A.eval n)) H := by
  apply (polynomial_divisor_criterion A (by omega) H).mpr
  refine ⟨2,fun p _ prime odd b=>?_⟩
  have grow:Tendsto (fun V:ℕ=>V^m) atTop atTop:=
    tendsto_atTop_mono (fun V=>Nat.le_self_pow mp.ne' V) tendsto_id
  have real:Tendsto (fun V:ℕ=>(V:ℝ)^m) atTop atTop:=by
    simpa only [Function.comp_def,Nat.cast_pow] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  exact odd_prime_density A m mp deg A.eval (fun _=>0) (by simp) (by simp) (by simp) prime odd (fun _=>H) b (real.const_div_atTop H)

#print axioms odd_prime_density
#print axioms odd_polynomial_density
end Green33PolynomialCurvature
