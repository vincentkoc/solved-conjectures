import Green51ShiftedBinomialLimits

/-! # Gaussian mass on each open half-line -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open MeasureTheory ProbabilityTheory Set
open scoped Topology

theorem normal_midpoint : normalCDF 0=1/2 := by
  let μ := gaussianReal (0:ℝ) 1
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have refl : μ.map (fun z : ℝ => -z)=μ := by simp [μ,gaussianReal_map_neg]
  have halves : μ.real (Iio 0)=μ.real (Ioi 0) := by
    calc
      μ.real (Iio 0) = (μ.map (fun z : ℝ => -z)).real (Iio 0) := by rw [refl]
      _ = μ.real (Ioi 0) := by
        unfold Measure.real
        rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 2
        ext z
        simp
  have edge : μ.real (Ioi 0)=μ.real (Ici 0) := measureReal_congr Ioi_ae_eq_Ici
  have both := measureReal_add_measureReal_compl (μ:=μ) (measurableSet_Iio (a:=(0:ℝ)))
  rw [compl_Iio,probReal_univ] at both
  change μ.real (Iio 0)=1/2
  linarith

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.normal_midpoint
