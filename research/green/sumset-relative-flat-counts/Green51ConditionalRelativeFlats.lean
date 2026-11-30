import Green51PhysicalRelativeFlats
import Green51GaussianFlatReadout
import Green51PositiveFlatCounts

/-! # Conditional concentration at every finite offset of the critical window -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Classical Topology

theorem joint_vanishes {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x ε : ℝ} (ep : 0<ε)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => jointFailure n r (p n) ε) atTop (𝓝 0) := by
  let P := fun (n k : ℕ) (D : Finset (Cube (n+2))) => bad (n+2-r) r k ε D
  have h := critical_comparison hr p ep center P (Eventually.of_forall fun t => Eventually.of_forall fun n _ =>
    ⟨fun _ _ _ h => h.2,fun _ _ D h => (Green51FlatMultiplicityLaw.positive_iff (r:=r) D).mp h.1⟩)
  apply h.congr'
  filter_upwards [eventually_ge_atTop r] with n room
  exact (physical_bad_eq (by omega : r<n+2) (p n) ε).symm

open MeasureTheory ProbabilityTheory Set in
theorem cdf_positive (x : ℝ) : 0< normalCDF x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have impossible := gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero h
  exact ENNReal.top_ne_zero (by simpa only [Real.volume_Iio] using impossible)

theorem conditional_relative {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x ε : ℝ} (ep : 0<ε)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => jointFailure n r (p n) ε/present n r (p n)) atTop (𝓝 0) := by
  have h := (joint_vanishes hr p ep center).div (gaussian_readout hr p center) (cdf_positive (-x)).ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop r] with n room
  rw [present_eq (by omega : r< n+2)]
  rfl

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.joint_vanishes
#print axioms Green51AffineCountConcentration.cdf_positive
#print axioms Green51AffineCountConcentration.conditional_relative
