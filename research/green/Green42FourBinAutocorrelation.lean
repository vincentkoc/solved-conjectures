import Green42DilationOfHat
import Green42TentSplineFourier
import Green42ThreeStepSharpness

/-! Autocorrelation of four half-unit bins with weights constant on three pieces. -/

open Green42RealRadialTransform Green42DilationOfHat Green42TentSplineFourier
open Green42ThreeStepSharpness Finset

namespace Green42FourBinAutocorrelation

noncomputable def loc (i : ℕ) : ℝ := (i:ℝ)/2

noncomputable def corr (e : ℝ) : ℝ → ℝ := spline (range 4) (bin e) loc hat

noncomputable def mass (e : ℝ) : ℝ := ∑ i ∈ range 4, |bin e i|

theorem continuous_corr (e : ℝ) : Continuous (corr e) := by
  unfold corr spline
  unfold hat
  fun_prop

theorem even_corr (e : ℝ) : (corr e).Even := by
  intro x
  unfold corr spline
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show -x+(loc j-loc i)=-(x+(loc i-loc j)) by ring,hat_even]
  ring

theorem support_corr (e x : ℝ) (hx : 2 ≤ |x|) : corr e x=0 := by
  unfold corr spline
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hI : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by have := mem_range.mp hi; omega)
  have hJ : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by have := mem_range.mp hj; omega)
  suffices 1/2 ≤ |x+(loc i-loc j)| by rw [hat_vanish this,mul_zero]
  dsimp [loc]
  have iz : 0 ≤ (i:ℝ) := by positivity
  have jz : 0 ≤ (j:ℝ) := by positivity
  rcases le_abs.mp hx with h|h
  · exact (by linarith : 1/2≤x+(i/2-j/2)).trans (le_abs_self _)
  · exact (by linarith : 1/2≤ -(x+(i/2-j/2))).trans (neg_le_abs _)

theorem at_zero (e : ℝ) : corr e 0=energy e := by
  rw [(values e).2.1]
  norm_num [corr,spline,sum_range_succ,bin,Green42WindowShiftDegrees.direction,loc,hat]
  ring

theorem at_half (e : ℝ) : corr e (1/2)=shifted e := by
  rw [(values e).2.2]
  norm_num [corr,spline,sum_range_succ,bin,Green42WindowShiftDegrees.direction,loc,hat]
  ring

theorem abs_bound (e x : ℝ) : |corr e x| ≤ (mass e)^2 := by
  unfold corr spline mass
  rw [sq,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
  simp only [abs_mul]
  exact mul_le_of_le_one_right (by positivity) (hat_bound _)

theorem symbol_bound (e w : ℝ) : ‖symbol (range 4) (bin e) loc w‖ ≤ mass e := by
  unfold symbol mass
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  simp [phase_norm,Real.norm_eq_abs]

theorem symbol_zero (e : ℝ) : symbol (range 4) (bin e) loc 0=(total e:ℂ) := by
  simp [symbol,phase,total]

theorem density_corr (e w : ℝ) : density (corr e) w =
    ‖symbol (range 4) (bin e) loc w‖^2*density hat w := by
  simp only [density,corr,multiplier _ _ _ _ hat_integrable,Complex.re_ofReal_mul]

end Green42FourBinAutocorrelation
