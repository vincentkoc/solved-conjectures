import Green53DualFrameSections
import Green53DualVectorGaussian
import Green53MatchedRowsLimit

/-! # The matched and flipped Gaussian scores under short-relation independence -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings Green53DirectionalPairs
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I]

def frameRelations {J:Type*} [Fintype J] (b:I→V J≃ₗ[F]V J) (d:ℕ) :=
  relationFree (fun p:I×J=>row (b p.1) p.2) d

theorem split_gaussian {J:ℕ→Type*} [∀ n,Fintype (J n)]
    (b:(n:ℕ)→I→V (J n)≃ₗ[F]V (J n)) (c:(n:ℕ)→I→V (J n)) (y:(n:ℕ)→V (J n))
    (h:ℕ→ℝ) (g:Tendsto h atTop atTop) (free:∀ d,∀ᶠ n in atTop,frameRelations (b n) d)
    (s:I×Bool→ℝ) (conv:∀ p,Tendsto (fun n=>(splitCount (b n) (y n) p:ℝ)/(h n)^2) atTop (𝓝 (s p))) :
    Tendsto (fun n=>vectorLaw (rows (b n)) (fun p r=>splitWeight (b n) (c n) (y n) p r/h n)) atTop
      (𝓝 (⟨multivariateGaussian 0 (diagonal s),inferInstance⟩:ProbabilityMeasure _)) := by
  classical
  apply vector_limit _ _ (fun n=>(h n)⁻¹) (tendsto_inv_atTop_zero.comp g)
  · filter_upwards [g.eventually_gt_atTop 0] with n hp p r _
    rw [abs_div,abs_of_pos hp,←one_div]
    exact div_le_div_of_nonneg_right (split_bound _ _ _ _ _) hp.le
  · intro d
    filter_upwards [free d] with n hn
    apply image_independent (fun p:I×J n=>row (b n p.1) p.2) _ d _ hn
    intro x
    obtain ⟨p,_,eq⟩ := mem_image.mp x.property
    exact ⟨p,eq⟩
  · intro p q
    by_cases eq:p=q
    · subst q
      rw [diagonal_apply_eq]
      apply (conv p).congr'
      filter_upwards [free 2] with n hn
      rw [split_gram (b n) (c n) (y n) (h n) (injective_of_two _ hn),diagonal_apply_eq]
    · apply tendsto_const_nhds.congr'
      filter_upwards [free 2] with n hn
      rw [split_gram _ _ _ _ (injective_of_two _ hn)]
      simp [diagonal_apply_ne _ eq]

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.frameRelations
#print axioms Green53DualDistancePairs.split_gaussian
