import Green33SquareModelGapSieve
import Green33ConstantResidualGrid
import Green33NonconstantModelResidual
import Green33AllOddPolynomialSizes

/-! On every nonconstant polynomial sequence of sizes with natural
coefficients, bounded-deficit ordinary abelian two-bases have zero upper
Banach density of admissible indices. This includes all size budgets
and radius-two lattice coverings at every fixed surplus. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33PolynomialBudgets Green33PolynomialCurvature Green33AbelianDefect
open scoped Classical Topology

theorem even_polynomial_sizes (A:ℕ[X]) (m H:ℕ) (mp:0 < m) (deg:A.natDegree=2*m) :
    zeroDensity (fun h n=>occurs h (A.eval n)) H := by
  have ad:0<A.natDegree:=by omega
  obtain ⟨s,sp,sf,_,_,F,fd,model⟩:=even_polynomial_model A m mp deg
  have pos:0<F.natDegree:=by omega
  by_cases one:s=1
  case neg => exact squarefree_model_density A ad H s sp sf one F pos model
  have rat:Tendsto (fun n:ℕ=>(Real.sqrt (A.eval n:ℕ):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0):=by
    simpa only [one,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,one_mul] using model
  by_cases rem:0<(A.map (Nat.castRingHom ℚ)-F^2).natDegree
  · exact nonconstant_residual_density A ad H F pos rat rem
  obtain ⟨d,dp,P,pd,grid⟩:=positive_grid F
  obtain ⟨t,res⟩:=constant_residual_grid A F (by omega) d P grid
  apply sparse_from_signed_gaps
  intro j _
  apply square_model_gap_sieve A ad P (by omega) d H j dp t res
  · intro p high pp
    exact prime_sign_exceptions H j A.eval (eval_grows A ad) F pos rat d dp P grid pp high
  intro p ph l lh pp lp diff
  exact pair_sign_exceptions H j A.eval (eval_grows A ad) F pos rat d dp P grid pp lp ph lh diff

/-- Exact sizes and arbitrary finite abelian witness groups. -/
theorem all_polynomial_sizes (A:ℕ[X]) (ad:0<A.natDegree) (H:ℕ) :
    zeroDensity (fun h n=>occurs h (A.eval n)) H := by
  rcases Nat.even_or_odd A.natDegree with ⟨m,eq⟩|odd
  · exact even_polynomial_sizes A m H (by omega) (by omega)
  exact all_odd_sizes A odd H

/-- Every translated window of indices, for ordinary bases of size at most A(n). -/
theorem all_polynomial_budgets (A:ℕ[X]) (ad:0<A.natDegree) (H:ℕ) :
    zeroDensity (fun h n=>budgetOccurs h (A.eval n)) H :=
  (polynomial_budget_iff A ad H).mpr (all_polynomial_sizes A ad H)

/-- Covers of the integer lattice by radius-two Lee balls at polynomial dimensions. -/
theorem all_polynomial_lattices (A:ℕ[X]) (ad:0<A.natDegree) (t:ℕ) :
    zeroDensity (fun _ n=>latticeOccurs t (A.eval n)) t := by
  let B:ℕ[X]:=C 2*A+C 1
  have bd:0<B.natDegree:=by dsimp [B];rw [natDegree_add_C,natDegree_C_mul (by decide : (2:ℕ)≠0)];exact ad
  apply lee_of_polynomial_budget A t
  simpa [B] using all_polynomial_budgets B bd (2*t)

#print axioms even_polynomial_sizes
#print axioms all_polynomial_sizes
#print axioms all_polynomial_budgets
#print axioms all_polynomial_lattices
end Green33PolynomialRigidity
