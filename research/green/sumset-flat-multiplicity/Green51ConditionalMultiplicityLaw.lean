import Green51GaussianFlatMultiplicity
import Green51PositiveFlatCounts
import Green51GaussianMidpoint

/-! # The conditional half-normal count law at the midpoint -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Filter Real Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51GaussianPlaneWindow Green51OmissionHyperplaneWindow
open scoped Classical Topology

noncomputable def conditionalTail (n r : ℕ) (p v : ℝ) :=
  prob p (univ : Finset (Cube (n+2))) (fun A => 0< contained r A ∧ v< log (1+(contained r A:ℝ)))/present n r p

theorem conditional_midpoint {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {y : ℝ} (yp : 0< y)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 0)) :
    Tendsto (fun n => conditionalTail n r (p n) (y*sqrt (flatTarget r n))) atTop (𝓝 (2*normalCDF (-y/gain r))) := by
  have num := scaled_tail hr p yp center
  rw [sub_zero] at num
  have den := gaussian_readout hr p center
  rw [neg_zero,normal_midpoint] at den
  have quot := num.div den (by norm_num : (1/2:ℝ)≠0)
  convert quot.congr' ?_ using 1
  · ring
  filter_upwards [eventually_ge_atTop r] with n room
  unfold conditionalTail
  rw [exact_conditional _ _ _ _ (mul_nonneg yp.le (sqrt_nonneg _)),present_eq (by omega : r< n+2)]
  rfl

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.conditional_midpoint
