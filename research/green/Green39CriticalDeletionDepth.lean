import Green39SquareSpacingScales

/-! # Effective gap intensity and normalized deletion depth on square-root slices -/

open Filter Real Green39SquareSpacingScales Green39TrimmedTupleBounds
open scoped Topology

namespace Green39CriticalDeletionDepth

theorem scales (p k m t : ℕ → ℕ) {c β : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (inside : ∀ᶠ u in atTop, t u < m u)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c))
    (depth : Tendsto (fun u => exp (-((t u:ℝ)/k u))) atTop (𝓝 β)) :
    let r := fun u => decay (k u) (p u-k u)
    Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun u => (k u:ℝ)*r u^(m u)) atTop (𝓝 (exp (-c))) ∧
      Tendsto (fun u => r u^(t u)) atTop (𝓝 β) := by
  intro r
  have top : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have short := (lengths k m grow center).1
  have fit : ∀ᶠ u in atTop, k u≤p u :=
    (sq.and (grow.eventually_ge_atTop 1)).mono (fun u ⟨h,hk⟩ => by nlinarith [h.1])
  have exp_err (w : ℕ → ℕ) (range : ∀ᶠ u in atTop, w u ≤ m u) :
      Tendsto (fun u => exp (-(exponent (p u) (k u) (w u)-(w u:ℝ)/k u))) atTop (𝓝 1) := by
    have lim := continuous_exp.continuousAt.tendsto.comp (exponent_error p k m w grow sq range short).neg
    simpa only [Function.comp_def,neg_zero,exp_zero] using lim
  have oneErr := exponent_error p k m (fun _ => 1) grow sq (inside.mono fun u h => by omega) short
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop top
  have slope : Tendsto (fun u => exponent (p u) (k u) 1) atTop (𝓝 0) := by
    simpa only [Nat.cast_one,zero_add,sub_add_cancel] using oneErr.add inv
  have combined := (exponent_error p k m m grow sq (Eventually.of_forall fun _ => le_rfl) short).add center
  have middle : Tendsto (fun u => exponent (p u) (k u) (m u)-log (k u)) atTop (𝓝 c) := by
    simpa only [zero_add,sub_add_sub_cancel] using combined
  refine ⟨?_,?_,?_⟩
  · have lim := continuous_exp.continuousAt.tendsto.comp slope.neg
    rw [neg_zero,exp_zero] at lim
    apply lim.congr'
    filter_upwards [fit] with u hu
    simpa only [pow_one,Function.comp_apply] using (power hu 1).symm
  · have lim := continuous_exp.continuousAt.tendsto.comp middle.neg
    apply lim.congr'
    filter_upwards [fit,top.eventually_gt_atTop 0] with u hu hk
    change exp (-(exponent (p u) (k u) (m u)-log (k u)))=(k u:ℝ)*decay (k u) (p u-k u)^(m u)
    rw [power hu,neg_sub,exp_sub,exp_log hk,exp_neg,div_eq_mul_inv]
  · have lim := (exp_err t (inside.mono fun u h => h.le)).mul depth
    rw [one_mul] at lim
    apply lim.congr'
    filter_upwards [fit] with u hu
    dsimp only [r]
    rw [power hu,←exp_add]
    congr 1
    ring

#print axioms scales

end Green39CriticalDeletionDepth
