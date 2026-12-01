import Green51PolynomialObservationCells

/-! # Asymptotic joint laws of polynomial observations and low-rank trace maps -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green53PolynomialColours
open scoped Classical Topology BigOperators

namespace Green51TwistedGraphs

theorem joint_comparison {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype (Module.Dual F V)] (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (P A : ∀ n,K n → V) (a : ∀ n, Module.Dual F V → K n)
    (tr : ∀ n l x,l (A n x)=Algebra.trace F (K n) (a n l*x))
    (degrees : ∀ n (l : Module.Dual F V),Degree d (fun x => l (P n x))) (v : V) :
    Tendsto (fun n => mass (fun x => P n x+A n x⁻¹) v-
      mass (fun xy : K n×K n => P n xy.1+A n xy.2) v) atTop (𝓝 0) := by
  classical
  have component (l : Module.Dual F V) := mixed_average d K grow (fun n => a n l)
    (fun n x => l (P n x)) (fun n => degrees n l)
  have total := tendsto_finsetSum (univ : Finset (Module.Dual F V))
    (fun l _ => (tendsto_const_nhds (x := (sign (l v):ℝ))).mul (component l))
  simp only [mul_zero,sum_const_zero] at total
  simp_rw [diagonal_projection _ _ _ (tr _) v,independent_projection _ _ _ (tr _) v,
    ←sub_div,←sum_sub_distrib,←mul_sub]
  simpa only [zero_div] using total.div_const (Fintype.card (Module.Dual F V):ℝ)

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.joint_comparison
