import Green39SquareSliceDepthLimit

/-! # Uniform exponential scales for all hole offsets inside the critical interval -/

open Filter Real Green39CouponWindowScale Green39SquareSliceDepthLimit Green39TrimmedTupleBounds
open scoped Topology

namespace Green39SquareSpacingScales

noncomputable def exponent (p k w : ℕ) : ℝ := (w:ℝ)*(k-1:ℕ)/(p-1:ℕ)

theorem lengths (k m : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c)) :
    Tendsto (fun u => ((m u:ℝ)/k u)/k u) atTop (𝓝 0) ∧
      ∀ᶠ u in atTop, (m u:ℝ) ≤ 2*(k u:ℝ)*log (k u) := by
  have top : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have logs := log_top.comp grow
  have small := (center.div_atTop top).add ((log_loss 1).comp grow)
  have ratio := (center.div_atTop logs).add_const (1:ℝ)
  rw [zero_add] at ratio
  constructor
  · simp only [zero_add] at small
    apply small.congr
    intro u
    dsimp
    rw [pow_one,←add_div,sub_add_cancel]
  · filter_upwards [ratio.eventually_lt_const (show (1:ℝ)<2 by norm_num),
      logs.eventually_gt_atTop 0,top.eventually_gt_atTop 0] with u hu hl hk
    change ((m u:ℝ)/k u-log (k u))/log (k u)+1 < 2 at hu
    have divlt : ((m u:ℝ)/k u-log (k u))/log (k u) < 1 := by linarith
    change 0 < log (k u) at hl
    have le := (div_lt_iff₀ hl).mp divlt
    have v : (m u:ℝ)/k u ≤ 2*log (k u) := by linarith
    have result := (div_le_iff₀ hk).mp v
    linarith only [result, mul_comm (k u:ℝ) (log (k u))]

theorem exponent_error (p k m w : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (squares : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (range : ∀ᶠ u in atTop, w u ≤ m u)
    (short : Tendsto (fun u => ((m u:ℝ)/k u)/k u) atTop (𝓝 0)) :
    Tendsto (fun u => exponent (p u) (k u) (w u)-(w u:ℝ)/k u) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have upper := short.const_mul 4
  rw [mul_zero] at upper
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ upper
  filter_upwards [grow.eventually_ge_atTop 2,squares,range] with u ku sq wm
  obtain ⟨low,hi⟩ := slope ku sq.1 sq.2
  have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0<k u by omega)
  let z := (k u:ℝ)*(k u-1:ℕ)/(p u-1:ℕ)
  let l := (w u:ℝ)/k u
  have ln : 0 ≤ l := by dsimp [l]; positivity
  have eqn : exponent (p u) (k u) (w u)=z*l := by
    dsimp [exponent,z,l]
    field_simp
  have diff : z*l-l = -((1-z)*l) := by ring
  rw [Real.norm_eq_abs,eqn,diff,abs_neg,abs_of_nonneg (mul_nonneg low ln)]
  have cap : l ≤ (m u:ℝ)/k u := div_le_div_of_nonneg_right (by exact_mod_cast wm) kp.le
  calc
    _ ≤ (4/(k u:ℝ))*((m u:ℝ)/k u) := mul_le_mul hi cap ln (by positivity)
    _ = _ := by ring

theorem power {p k : ℕ} (fit : k≤p) (w : ℕ) :
    decay k (p-k)^w=exp (-(exponent p k w)) := by
  rw [decay,←exp_nat_mul,Nat.add_sub_of_le fit]
  unfold exponent
  congr 1
  ring

#print axioms lengths
#print axioms exponent_error
#print axioms power

end Green39SquareSpacingScales
