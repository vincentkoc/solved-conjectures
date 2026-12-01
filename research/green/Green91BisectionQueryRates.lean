import Green91AdaptiveQueryLowerBound
import Green91QueryTailConstants

/-! # Uniform exponential failure below a positive quadratic query budget -/

open Real Green91AdaptiveQueryLowerBound Green91QueryTailConstants Green91FairTranscriptBudget
open Green91AdaptiveQueryCylinder Green91UniformGraphCube

namespace Green91BisectionQueryRates

theorem scalar_cost (x r c q : ℝ) (hr : 0 < r) (hc : 0 < c) (hroot : r^2=x)
    (hq : q ≤ c^2*x^2) :
    2*q*(1/(c*r))^2 - (1/(c*r))*(4*c*x*r) ≤ -2*x ∧
      x/2+(2/r)*(4*c*x*r)+2*q/x ≤ x*(1/2+8*c+2*c^2) := by
  subst x
  constructor
  · calc
      _ ≤ 2*(c^2*(r^2)^2)*(1/(c*r))^2 - (1/(c*r))*(4*c*r^2*r) := by gcongr
      _ = _ := by field_simp;ring
  · calc
      _ ≤ r^2/2+(2/r)*(4*c*r^2*r)+2*(c^2*(r^2)^2)/r^2 := by gcongr
      _ = _ := by field_simp;ring

noncomputable def error (η : ℝ) (n : ℕ) : ℝ :=
  (4*exp (-2))^n + (exp (-(tilt η*η/4)))^n

theorem uniform {n : ℕ} (hn : 2 ≤ n) (T : Algorithm n) (hf : fresh T (edges n))
    (η : ℝ) (hp : 0 < η) (budget : (depth T : ℝ) ≤ (scale η)^2*(n:ℝ)^2) :
    (Green91.prob n (succeeds T ((1/2+η)*n))).toReal ≤ error η n := by
  have hc := scale_pos hp
  have ht := tilt_pos hp
  have xn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hr := sqrt_pos_of_pos xn
  let u := 1/(scale η*sqrt n)
  let B := 4*scale η*(n:ℝ)*sqrt n
  have h := finite_bound hn T hf u (tilt η) B ((1/2+η)*n) (by dsimp [u];positivity) ht.le
  obtain ⟨ha,hb⟩ := scalar_cost n (sqrt n) (scale η) (depth T) hr hc (sq_sqrt xn.le) budget
  have em : 0 ≤ (exp (2*tilt η)-1)/2 := by
    have := Real.one_le_exp_iff.2 (show 0≤2*tilt η by positivity);linarith
  apply h.trans
  unfold error
  apply add_le_add
  · rw [mul_pow,← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    change 2*(depth T:ℝ)*(1/(scale η*sqrt n))^2 -
      (1/(scale η*sqrt n))*(4*scale η*(n:ℝ)*sqrt n) ≤ _
    linarith only [ha]
  · rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_left hb em
    have h₂ := mul_le_mul_of_nonneg_left (conditional_rate hp) xn.le
    dsimp only [B]
    linarith only [h₁,h₂]

open Filter
open scoped Topology

theorem error_tends_to_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (error η) atTop (𝓝 0) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤4*exp (-2) by positivity) revealed_base
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(tilt η*η/4))).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (div_pos (mul_pos (tilt_pos hη) hη) (by norm_num))))
  change Tendsto (fun n : ℕ => (4*exp (-2))^n+(exp (-(tilt η*η/4)))^n) atTop (𝓝 0)
  simpa only [zero_add] using h₀.add h₁

#print axioms uniform
#print axioms error_tends_to_zero
end Green91BisectionQueryRates
