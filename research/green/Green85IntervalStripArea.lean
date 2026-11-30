import Green85IntervalDiagonalBand
import Green85IntervalStripIntegral

/-! # Exact measure of the diagonal band -/

namespace Green85IntervalStripArea

open Set MeasureTheory Real Green85IntervalOverlap Green85IntervalDiagonalBand Green85IntervalStripIntegral
open scoped ENNReal Topology

theorem width_eq (r x : ℝ) : width r x = min 1 (x+r) - max 0 (x-r) := by
  unfold width ramp
  grind

theorem width_nonneg {r x : ℝ} (rp : 0 ≤ r) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ width r x := by
  rw [width_eq]
  exact sub_nonneg.mpr (max_le (le_min (by norm_num) (by linarith [hx.1]))
    (le_min (by linarith [hx.2]) (by linarith)))

theorem strip_measure {r : ℝ} (rp : 0 ≤ r) (rt : r ≤ 1) :
    volume (strip r) = ENNReal.ofReal (2*r-r^2) := by
  classical
  let I := Ioo (0:ℝ) 1
  have fib (x : ℝ) : volume (vertical (strip r) x) =
      I.indicator (fun x => ENNReal.ofReal (width r x)) x := by
    by_cases hx : x ∈ I
    · rw [strip_section hx,Real.volume_Ioo,indicator_of_mem hx,width_eq]
    · simp [section_empty hx,indicator_of_notMem hx]
  have intg : IntegrableOn (width r) I := ((width_continuous r).continuousOn.integrableOn_Icc).mono_set
    Ioo_subset_Icc_self
  have nonneg : 0 ≤ᵐ[volume.restrict I] width r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => width_nonneg rp (Ioo_subset_Icc_self hx)
  have area : (∫ x in I, width r x) = 2*r-r^2 := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo,I]
      using integral_width rp rt
  rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_apply (strip_open r).measurableSet]
  change (∫⁻ x, volume (vertical (strip r) x)) = _
  simp_rw [fib]
  rw [lintegral_indicator measurableSet_Ioo,← ofReal_integral_eq_lintegral_ofReal intg nonneg,area]

theorem strip_mass {r : ℝ} (rp : 0 ≤ r) (rt : r ≤ 1) : (volume (strip r)).toReal = 2*r-r^2 := by
  rw [strip_measure rp rt,ENNReal.toReal_ofReal]
  nlinarith [mul_nonneg rp (sub_nonneg.mpr rt)]

end Green85IntervalStripArea

#print axioms Green85IntervalStripArea.width_eq
#print axioms Green85IntervalStripArea.width_nonneg
#print axioms Green85IntervalStripArea.strip_measure
#print axioms Green85IntervalStripArea.strip_mass
