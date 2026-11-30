import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The area integral for symmetric diagonal strips -/

namespace Green85IntervalStripIntegral

open Set MeasureTheory intervalIntegral

def ramp (r x : ℝ) : ℝ := max (x-r) 0

def width (r x : ℝ) : ℝ := 1-ramp r x-ramp r (1-x)

theorem ramp_continuous (r : ℝ) : Continuous (ramp r) := by unfold ramp; fun_prop

theorem width_continuous (r : ℝ) : Continuous (width r) := by unfold width ramp; fun_prop

theorem integral_ramp {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in (0:ℝ)..1, ramp r x = (1-r)^2/2 := by
  have left : (∫ x in (0:ℝ)..r, ramp r x) = 0 := by
    calc
      _ = ∫ _x in (0:ℝ)..r, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hr] at hx
        exact max_eq_right (by linarith [hx.2])
      _ = _ := by simp
  have right : (∫ x in r..1, ramp r x) = ∫ x in r..1, x-r := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr1] at hx
    exact max_eq_left (sub_nonneg.mpr hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals ((ramp_continuous r).intervalIntegrable 0 r)
    ((ramp_continuous r).intervalIntegrable r 1),left,right,zero_add,
    intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => r) (continuous_id.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem integral_width {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in (0:ℝ)..1, width r x = 2*r-r^2 := by
  have reflected : (∫ x in (0:ℝ)..1, ramp r (1-x)) = (1-r)^2/2 := by
    rw [intervalIntegral.integral_comp_sub_left]
    simpa using integral_ramp hr hr1
  unfold width
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => 1-ramp r x) (g := fun x : ℝ => ramp r (1-x)) ((continuous_const.sub (ramp_continuous r)).intervalIntegrable ..)
      (((ramp_continuous r).comp (continuous_const.sub continuous_id)).intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := ramp r) (continuous_const.intervalIntegrable ..) ((ramp_continuous r).intervalIntegrable ..),
    intervalIntegral.integral_const,integral_ramp hr hr1,reflected]
  simp only [smul_eq_mul]
  ring

end Green85IntervalStripIntegral

#print axioms Green85IntervalStripIntegral.ramp
#print axioms Green85IntervalStripIntegral.width
#print axioms Green85IntervalStripIntegral.ramp_continuous
#print axioms Green85IntervalStripIntegral.width_continuous
#print axioms Green85IntervalStripIntegral.integral_ramp
#print axioms Green85IntervalStripIntegral.integral_width
