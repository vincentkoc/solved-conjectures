import Green51FifthPowerTraceBudget
import Green51LinearObservationMixing

/-! # The scalar spectrum of the independent octic observation model -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51TwistedGraphs

variable {K V : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable [AddCommGroup V] [Module F V]

theorem fifth_lower (a b : K) :
    -4*Real.sqrt (Fintype.card K:ℝ) ≤ (fifthSum a b:ℝ) := by
  by_contra! small
  have sqroot := Real.sq_sqrt (show 0≤(Fintype.card K:ℝ) by positivity)
  have pos : 0 ≤ 4*Real.sqrt (Fintype.card K:ℝ) := by positivity
  have neg : fifthSum a b<0 := by
    exact_mod_cast (show (fifthSum a b:ℝ)<0 by linarith)
  have square : (fifthSum a b:ℝ)^2 ≤ 16*(Fintype.card K:ℝ) := by exact_mod_cast uniform_square a b neg
  have hs : (fifthSum a b:ℝ) < -(4*Real.sqrt (Fintype.card K:ℝ)) := by simpa only [neg_mul] using small
  have flip := neg_lt_neg hs
  rw [neg_neg] at flip
  have gain := pow_lt_pow_left₀ flip pos (by decide : (2:ℕ)≠0)
  nlinarith only [square,sqroot,gain]

theorem triple_character (D E A B : K →ₗ[F] V) (l : Module.Dual F V) :
    (∑ p : (K×K)×K,sign (l (D (p.1.1^5)+E p.1.1+A p.1.2+B p.2)))=
      fifthSum (coefficient D l) (coefficient E l)*
      (if coefficient A l=0 then (Fintype.card K:ℤ) else 0)*
      (if coefficient B l=0 then (Fintype.card K:ℤ) else 0) := by
  classical
  have one (x y z : K) : sign (l (D (x^5)+E x+A y+B z))=
      additive (coefficient D l*x^5+coefficient E l*x)*additive (coefficient A l*y)*additive (coefficient B l*z) := by
    simp only [map_add,coefficient_eval D,coefficient_eval E,coefficient_eval A,coefficient_eval B,
      additive,sign_sum]
  simp only [Fintype.sum_prod_type,one,←mul_sum,orthogonal,←sum_mul,fifthSum]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.fifth_lower
#print axioms Green51TwistedGraphs.triple_character
