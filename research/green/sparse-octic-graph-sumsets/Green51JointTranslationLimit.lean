import Green51BinaryObservationConvolution
import Green51LinearObservationMixing

/-! # A uniform comparison after adding a further independent observation -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green53PolynomialColours
open scoped Classical Topology BigOperators

namespace Green51TwistedGraphs

theorem with_translation {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
    (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (P B : ∀ n,K n → V) (A : ∀ n,K n →ₗ[F] V)
    (degrees : ∀ n (l : Module.Dual F V),Degree d (fun x => l (P n x))) (v : V) :
    Tendsto (fun n => mass (fun xy : K n×K n => P n xy.1+A n xy.1⁻¹+B n xy.2) v-
      mass (fun p : (K n×K n)×K n => P n p.1.1+A n p.1.2+B n p.2) v) atTop (𝓝 0) := by
  classical
  have small := tendsto_finsetSum (univ : Finset V)
    (fun w _ => (linear_joint d K grow P A degrees w).abs)
  simp only [abs_zero,sum_const_zero] at small
  rw [Metric.tendsto_nhds] at small ⊢
  intro ε pos
  filter_upwards [small ε pos] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  have bound := translation_error (fun x : K n => P n x+A n x⁻¹)
    (fun p : K n×K n => P n p.1+A n p.2) (B n) v
  exact bound.trans_lt ((le_abs_self _).trans_lt hn)

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.with_translation
