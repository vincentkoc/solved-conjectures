import Green53RademacherProductWeights
import Green53ImaginaryTaylorIntegral
import Green53CosineGaussianProducts

/-! # A finite characteristic function bound from the dual distance -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts CunninghamChain.OrbitMoments
open scoped Classical
variable {J P:Type*} [Fintype J] [Fintype P]

theorem finite_transform (r:P→V J) (a:P→ℝ) (K:ℕ) (short:ShortIndependent r (2*K))
    (small:∀ p,|a p|≤1/2) :
    ‖transform (uniformWeight J) (reading r a) - ∏ p,(Real.cos (a p):ℂ)‖ ≤
      (1/2:ℝ)^(2*K)*(4*Real.exp (4*∑ p,(a p)^2)) := by
  have cmp := transform_comparison imaginary_taylor (uniformWeight J) (reading r a)
    (uniformWeight P) (reading coordinateRow a) (fun _=>by unfold uniformWeight; positivity)
    (fun _=>by unfold uniformWeight; positivity) K
  have poly : ∑ j∈range (2*K),‖coeff j‖*|moment (uniformWeight J) (reading r a) j-
      moment (uniformWeight P) (reading coordinateRow a) j|=0 := by
    apply sum_eq_zero
    intro j hj
    rw [match_moment r a (mem_range.mp hj).le short]
    simp
  rw [poly,zero_add,match_moment r a le_rfl short,coordinate_transform] at cmp
  have last := coordinate_even a small K
  rw [add_div] at cmp
  linarith

theorem finite_gaussian (r:P→V J) (a:P→ℝ) (K:ℕ) (short:ShortIndependent r (2*K))
    (small:∀ p,|a p|≤1/2) :
    ‖transform (uniformWeight J) (reading r a) - (Real.exp (∑ p,-(a p)^2/2):ℂ)‖ ≤
      (1/2:ℝ)^(2*K)*(4*Real.exp (4*∑ p,(a p)^2)) + ∑ p,|a p|^4 := by
  have h := product_error univ a (fun p _=>(small p).trans (by norm_num))
  have co : ‖(∏ p,(Real.cos (a p):ℂ))-(Real.exp (∑ p,-(a p)^2/2):ℂ)‖≤∑ p,|a p|^4 := by
    simpa only [←Complex.ofReal_prod,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∏ p,(Real.cos (a p):ℂ)) _).trans
    (add_le_add (finite_transform r a K short small) co)

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.finite_transform
#print axioms Green53DualDistancePairs.finite_gaussian
