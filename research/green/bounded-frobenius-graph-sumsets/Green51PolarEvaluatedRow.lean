import Green51PolarCoefficientPolynomial
import Green51PolarShiftedMonomials
import Green51PolarTraceRotation

/-! # Evaluation of the rotated coefficient in a full trace difference -/

open scoped Pointwise

open Finset Fintype Green51ReciprocalCubes Green51FibreBalance Green51QuarticGraphs MvPolynomial
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {A K : Type*} [Fintype A] [Field K] [CharP K 2] {s : ℕ}

theorem rotated_term (b : Fin (s+1) → ℕ) (c : K) (e : Equiv.Perm (Fin (s+1))) (L : ℕ) (h : Fin s → K) :
    eval h (monomial (exponent b e L) (c^(2^(L-b (e 0))))) = (term c b e h)^(2^(L-b (e 0))) := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),term,mul_pow,←Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [exponent_apply,pow_add,←pow_mul,Nat.mul_comm]

theorem evaluated_coefficient (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ) (h : Fin s → K) :
    eval h (polarCoefficient b c L) = ∑ a, ∑ e : Equiv.Perm (Fin (s+1)), (term (c a) (b a) e h)^(2^(L-b a (e 0))) := by
  classical
  simp only [polarCoefficient,map_sum,rotated_term]

theorem character_difference [Algebra F K] [Fintype K] (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ)
    (range : ∀ a j,b a j ≤ L) (h : Fin s → K) (z x : K) :
    cubeProduct (fun y => additive (∑ a,c a*y^(weight (b a)))) (s+1) (Fin.cons z h) x =
      additive ((eval h (polarCoefficient b c L))*z^(2^L)) := by
  classical
  rw [trace_product,cube_sum_family]
  simp_rw [shifted_power]
  apply congrArg sign
  change Algebra.trace F K _ = Algebra.trace F K _
  rw [evaluated_coefficient,sum_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact trace_sum univ (fun e : Equiv.Perm (Fin (s+1)) => term (c a) (b a) e h)
    (fun e => b a (e 0)) (fun e _ => range a (e 0)) z

end Green51ReducedTrace

#print axioms Green51ReducedTrace.rotated_term
#print axioms Green51ReducedTrace.evaluated_coefficient
#print axioms Green51ReducedTrace.character_difference
