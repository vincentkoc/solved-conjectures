import Green51LogarithmicVacancyScale
import Green51CriticalBernoulliMarks

/-! # The centering and logarithmic remainder in sampling probability -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Real Filter Green51GrowingOmissionLaw
open scoped Topology

noncomputable def threshold (n : ℕ) := log (((sites n).card:ℝ)/dimension n)
noncomputable def pairs (n : ℕ) : ℝ := 2*(2:ℝ)^n

theorem threshold_bound (n : ℕ) : threshold n≤ dimension n := by
  have d : 1≤ dimension n := by unfold dimension;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have cnt : 0<((sites n).card:ℝ) := by
    have h : 0<(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
    exact_mod_cast h
  have cap : ((sites n).card:ℝ)≤(2:ℝ)^(n+2) := by
    have h : (sites n).card≤2^(n+2) := by rw [sites_card,pow_add];omega
    exact_mod_cast h
  have lg := log_le_log cnt cap
  rw [log_pow] at lg
  rw [threshold,log_div cnt.ne' (by linarith : dimension n≠0)]
  have log2 : log 2≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cmp := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (n+2) : (0:ℝ)≤(n+2:ℕ))
  simp only [Nat.cast_add,Nat.cast_ofNat,mul_one] at lg cmp
  have := log_nonneg d
  unfold dimension at *
  linarith

theorem pairs_pos (n : ℕ) : 0< pairs n := by unfold pairs;positivity

theorem eventual_cell_scale (p : ℕ → Set.Icc (0:ℝ) 1) {y : ℝ}
    (window : Tendsto (fun n => sqrt (dimension n)*(pairs n*(p n:ℝ)^2-threshold n)) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop,(p n:ℝ)^2≤ dimension n/(2:ℝ)^n ∧ (p n:ℝ)^2≤1/2 := by
  have diff : Tendsto (fun n => pairs n*(p n:ℝ)^2-threshold n) atTop (𝓝 0) := by
    apply (window.div_atTop (tendsto_sqrt_atTop.comp dimension_grows)).congr'
    exact Filter.Eventually.of_forall fun n => mul_div_cancel_left₀ _ (sqrt_pos.mpr (by unfold dimension;positivity)).ne'
  have decay : Tendsto (fun n => dimension n/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [dimension] using shifted_polynomial_decay 1
  filter_upwards [diff.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n h cap
  have step : (p n:ℝ)^2≤ dimension n/(2:ℝ)^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    change 2*(2:ℝ)^n*(p n:ℝ)^2-threshold n<1 at h
    have th := threshold_bound n
    have d : 1≤ dimension n := by unfold dimension;linarith [Nat.cast_nonneg (α:=ℝ) n]
    nlinarith
  exact ⟨step,step.trans cap.le⟩

theorem logarithmic_identity {n : ℕ} {p : ℝ} (h : p^2≤1/2) :
    hole_mean n p=dimension n*exp (threshold n+pairs n*log (1-p^2)) := by
  have d : 0< dimension n := by unfold dimension;positivity
  have cnt : 0<((sites n).card:ℝ) := by
    have e : 0<(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
    exact_mod_cast e
  have pos : 0<1-p^2 := by linarith
  rw [exp_add,threshold,exp_log (div_pos cnt d)]
  have calcExp : exp (pairs n*log (1-p^2))=((1-p^2)^2)^(2^n) := by
    rw [←pow_mul,show pairs n=((2*2^n:ℕ):ℝ) by simp [pairs],exp_nat_mul,exp_log pos]
  rw [calcExp]
  unfold hole_mean vacancy single_cell
  field_simp

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.threshold_bound
#print axioms Green51GaussianPlaneWindow.pairs_pos
#print axioms Green51GaussianPlaneWindow.eventual_cell_scale
#print axioms Green51GaussianPlaneWindow.logarithmic_identity
