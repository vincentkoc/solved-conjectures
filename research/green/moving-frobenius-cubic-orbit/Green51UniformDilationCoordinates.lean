import Green51LinearObservationMixing
import Green51FullPowerTraceMean

/-! # trace coordinates after averaging the independent output displacement -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {K V : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] [AddCommGroup V] [Module F V]

noncomputable def joint (P : K → K) (A B : K →ₗ[F] V) (p : K×K) : V := A (P p.1)+B p.2

theorem component (P : K → K) (A B : K →ₗ[F] V) (l : Module.Dual F V) :
    ((∑ p : K×K,sign (l (joint P A B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ) =
    if coefficient B l=0 then ((∑ x : K,additive (P x*coefficient A l):ℤ):ℝ)/(Fintype.card K:ℝ) else 0 := by
  have one (x y : K) : sign (l (joint P A B (x,y)))=
      additive (P x*coefficient A l)*additive (coefficient B l*y) := by
    rw [joint,map_add,sign_sum,coefficient_eval,coefficient_eval,mul_comm (P x)]
    rfl
  have factor : (∑ p : K×K,sign (l (joint P A B p)))=
      (∑ x : K,additive (P x*coefficient A l))*(∑ y : K,additive (coefficient B l*y)) := by
    rw [Fintype.sum_prod_type,sum_mul]
    simp_rw [one,mul_sum]
  rw [factor,orthogonal,Fintype.card_prod]
  have card : (Fintype.card K:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  split <;> push_cast <;> field_simp <;> ring <;> simp_rw [mul_comm (coefficient A l)]

theorem mode_comparison (A B : K →ₗ[F] V) (l : Module.Dual F V) {j : ℕ} (hj : 0 < j) :
    |((∑ p : K×K,sign (l (joint (·^j) A B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ)-
      ((∑ p : K×K,sign (l (joint id A B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ)| ≤
      penalty (Fintype.card K) (j.gcd (Fintype.card K-1)) := by
  rw [component,component]
  split
  · exact mean_error hj (coefficient A l)
  · simp only [sub_self,abs_zero];unfold penalty;positivity

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.component
#print axioms Green51FrobeniusCubicOrbit.mode_comparison
