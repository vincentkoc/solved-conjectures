import Green51GeometricTailSandwich

/-! # Gaussian survival probabilities for the logarithmic number of distinct flats -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Filter Real Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51GaussianPlaneWindow Green51OmissionHyperplaneWindow
open scoped Classical Topology

theorem positive_tail {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x y : ℝ} (yp : 0< y)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (v : ℕ → ℝ) (scale : Tendsto (fun n => v n/sqrt (flatTarget r n)) atTop (𝓝 y)) :
    Tendsto (fun n => tail n r (p n) (v n)) atTop (𝓝 (normalCDF (-y/gain r-x))) := by
  let t (n : ℕ) := sqrt (sqrt (flatTarget r n))
  have z := critical_error hr p center t (fourth_scale hr).1
  have lo : Tendsto (fun n => (v n+t n)/sqrt (flatTarget r n)) atTop (𝓝 y) := by
    simpa only [add_div,add_zero] using scale.add (fourth_scale hr).2
  have hi : Tendsto (fun n => (v n-t n)/sqrt (flatTarget r n)) atTop (𝓝 y) := by
    simpa only [sub_div,sub_zero] using scale.sub (fourth_scale hr).2
  have L := (reference_limit hr p yp center _ lo).sub z
  have H := (reference_limit hr p yp center _ hi).add z
  rw [sub_zero] at L
  rw [add_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L H
    (Eventually.of_forall fun n => (tail_bounds n r (p n) (v n) (t n)).1)
    (Eventually.of_forall fun n => (tail_bounds n r (p n) (v n) (t n)).2)

theorem scaled_tail {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x y : ℝ} (yp : 0< y)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => tail n r (p n) (y*sqrt (flatTarget r n))) atTop (𝓝 (normalCDF (-y/gain r-x))) := by
  apply positive_tail hr p yp center
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => (mul_div_cancel_right₀ _ (sqrt_pos.mpr (target_pos hr n)).ne').symm

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.positive_tail
#print axioms Green51FlatMultiplicityLaw.scaled_tail
