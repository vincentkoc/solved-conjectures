import Green40LogarithmicScale

/-! # Logarithmic moments of the optimal Green 40 density over all lengths -/

open Finset Filter Topology Green40 Green40DensityEndpoints Green40ResidueDensityEndpoints
  Green40SupportingClassDensities Green40HarmonicSupportingValues Green40HarmonicPeriodSums
  Green40LogarithmicScale
open scoped Classical ENNReal

namespace Green40LogarithmicMomentLaw

noncomputable def logMoment (R m : ℕ) : ℝ :=
  ((2:ℝ)^m-1)/(R*m*Real.log 2)*∑ j : Fin R, classDensity R j.val^m

/-- Every positive integer moment of the optimum has an all-length logarithmic average. -/
theorem moment_law {R m : ℕ} (hr : 0 < R) (hm : 0 < m) :
    Tendsto (fun N : ℕ => moment R m N/Real.log N) atTop (𝓝 (logMoment R m)) := by
  have total := interpolate (R:=R) (a:=moment R m) hr (fun i j _ hij => by
    unfold moment
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    intros
    positivity) (period_limit hr hm)
  have loglim := interpolate (R:=R) (a:=fun n => Real.log n) hr (fun i j hi hij =>
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)) (log_start hr)
  have lim := total.div loglim (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have ident : periodMoment R m / Real.log 2 = logMoment R m := by
    unfold periodMoment logMoment
    rw [←Finset.sum_div]
    ring
  rw [ident] at lim
  apply lim.congr'
  filter_upwards [(block_up hr).eventually_ge_atTop 1] with N hN
  change (moment R m N / block R N)/(Real.log N / block R N) = _
  have nz : (block R N : ℝ) ≠ 0 := by positivity
  field_simp

/-- The radius-one logarithmic moments are simultaneous sharp lower bounds. -/
theorem moment_lower {R m : ℕ} (hr : 0 < R) (hm : 0 < m) :
    ((2:ℝ)^m-1)/(m*Real.log 2) ≤ logMoment R m := by
  have low : (R : ℝ) ≤ ∑ j : Fin R, classDensity R j.val^m := by
    calc (R : ℝ) = ∑ _ : Fin R, (1:ℝ) := by simp
         _ ≤ _ := Finset.sum_le_sum fun j _ => one_le_pow₀ (one_le_classDensity hr j.val)
  have rpos : (R : ℝ) ≠ 0 := by positivity
  have mpos : (m : ℝ) ≠ 0 := by positivity
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos : 0 ≤ ((2:ℝ)^m-1)/(R*m*Real.log 2) :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  calc _ = ((2:ℝ)^m-1)/(R*m*Real.log 2)*(R:ℝ) := by
          field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left low pos

theorem radius_one_moment (m : ℕ) :
    logMoment 1 m = ((2:ℝ)^m-1)/(m*Real.log 2) := by
  have cl : classDensity 1 0 = 1 := by
    have eq := lower_endpoint (by decide : 0 < 1)
    simp [radius_one.1] at eq
    exact le_antisymm (ENNReal.ofReal_le_one.mp eq.ge) (one_le_classDensity (by decide) 0)
  simp [logMoment,cl]

theorem logarithmic_mean_lower {R : ℕ} (hr : 0 < R) : 1/Real.log 2 ≤ logMoment R 1 := by
  convert moment_lower hr (by decide : 0 < 1) using 1
  norm_num

/-- For the first moment the finite-class formula is the arithmetic mean
of the supporting densities divided by log 2. -/
theorem mean_law {R : ℕ} (hr : 0 < R) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, (minDensity n R).toReal/n) / Real.log N) atTop
      (𝓝 ((∑ j : Fin R, classDensity R j.val)/(R*Real.log 2))) := by
  have lim := moment_law hr (by decide : 0 < 1)
  simpa [moment,logMoment,div_eq_inv_mul,show (2:ℝ)-1=1 by norm_num] using lim

#print axioms mean_law
#print axioms moment_law
#print axioms moment_lower
#print axioms radius_one_moment
#print axioms logarithmic_mean_lower
end Green40LogarithmicMomentLaw
