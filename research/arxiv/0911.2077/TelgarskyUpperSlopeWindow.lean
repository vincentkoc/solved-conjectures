import TelgarskySlopeMargin
import TelgarskySquaredUpperSlope

/-! A quantitative deficit in the binomial slope on the lower side of the critical window. -/

set_option pp.fullNames true

open ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem upper_slope_window (k : ℕ) (hk : 0 < k) {d γ : ℝ}
    (hd : 0 < d) (hu : d < 1 / 2)
    (hm : 8 * (k : ℝ) * d ^ 3 / (1 - 4 * d ^ 2) ^ 2 + γ ≤ 2 / (1 + 2 * d)) :
    let p : ℝ := 1 / 2 + d
    (k : ℝ) * ((2 * k).choose k : ℝ) * p ^ (k - 1) * (1 - p) ^ k <
      Real.exp (-γ * d) * normalSlope k p := by
  let p : ℝ := 1 / 2 + d
  let a := 4 * d ^ 2
  let v := p * (1 - p)
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : p < 1 := by dsimp [p]; linarith
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hq)
  have hv' : 4 * v = 1 - a := by dsimp [v,p,a]; ring
  have ha : 0 < 1 - a := by rw [← hv']; positivity
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have htwo : 2 * p = 1 + 2 * d := by dsimp [p]; ring
  have hs : (score k p) ^ 2 = 2 * (k : ℝ) * a / (1 - a) := by
    rw [score_square k hp hq]; dsimp [a,p]; ring
  have he : (4 * v) ^ (2 * k + 3) ≤
      (2 * p) ^ 2 * Real.exp (-(score k p) ^ 2) * Real.exp (-γ * d) ^ 2 := by
    rw [hv',hs,htwo]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_pow, Real.log_exp]
    have hm' := slope_log_margin (k := (k : ℝ)) (by positivity) hd hu hm
    change (k : ℝ) * (Real.log (1 - a) + a / (1 - a)) - Real.log (1 + 2 * d) ≤ -γ * d at hm'
    have hlog := Real.log_nonpos ha.le (by linarith only [ha₀])
    have hr : 2 * (k : ℝ) * a / (1 - a) = 2 * ((k : ℝ) * (a / (1 - a))) := by ring
    rw [hr]
    push_cast
    linarith only [hm',hlog]
  apply squared_slope_upper k hk (v := v) hp hv _ (Real.exp_pos _) (Real.exp_pos _) _ (gaussian_slope_squared k hp hq) he
  · unfold normalSlope
    positivity [gaussianPDFReal_nonneg 0 1 (score k p)]
  · have he' : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    dsimp [v]
    rw [mul_pow, ← he']
    ring

#print axioms Arxiv.«0911.2077».UpperHalf.upper_slope_window

end Arxiv.«0911.2077».UpperHalf
