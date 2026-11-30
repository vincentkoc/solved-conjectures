import Green39ProgressionBudgetRegimes

/-! # The miss probability of independent trials at and above the reciprocal frequency -/

open Real Filter Topology

namespace Green39CatalogueTrialLimit

variable {ι : Type*} {l : Filter ι} {B : ι → ℝ} {n : ι → ℕ}

private theorem log_bounds {u : ℝ} (sm : u<1/2) :
    -u-2*u^2 ≤ log (1-u) ∧ log (1-u)≤ -u := by
  have pos : 0<1-u := by linarith
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos pos)
    apply (le_sub_iff_add_le).mpr
    have m := mul_le_mul_of_nonneg_left sm.le (sq_nonneg u)
    apply le_of_mul_le_mul_right _ pos
    rw [add_mul,inv_mul_cancel₀ pos.ne'];nlinarith only [m]
  · linarith only [log_le_sub_one_of_pos pos]

theorem poisson {u : ι → ℝ} {t : ℝ} (sm : Tendsto u l (𝓝 0))
    (mean : Tendsto (fun i => (n i:ℝ)*u i) l (𝓝 t)) :
    Tendsto (fun i => (1-u i)^(n i)) l (𝓝 (exp (-t))) := by
  have variance := mean.mul sm
  simp only [mul_zero] at variance
  have lo := mean.neg.sub (variance.const_mul 2)
  simp only [mul_zero,sub_zero] at lo
  have h : Tendsto (fun i => (n i:ℝ)*log (1-u i)) l (𝓝 (-t)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo mean.neg
    all_goals
      filter_upwards [sm.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i small
      have bounds := log_bounds small
    · have h := mul_le_mul_of_nonneg_left bounds.1 (Nat.cast_nonneg (n i))
      change -((n i:ℝ)*u i)-2*((n i:ℝ)*u i*u i)≤_
      nlinarith only [h]
    · exact (mul_le_mul_of_nonneg_left bounds.2 (Nat.cast_nonneg (n i))).trans_eq (by ring)
  have lim := Real.continuous_exp.continuousAt.tendsto.comp h
  apply lim.congr'
  filter_upwards [sm.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i tiny
  change exp ((n i:ℝ)*log (1-u i))=(1-u i)^(n i)
  rw [←log_pow,exp_log (pow_pos (sub_pos.mpr tiny) _)]

theorem finite (grow : Tendsto B l atTop) {t : ℝ} (size : Tendsto (fun i => (n i:ℝ)/B i) l (𝓝 t))
    (b : ℝ) : Tendsto (fun i => (1-b/B i)^(n i)) l (𝓝 (exp (-b*t))) := by
  let u := fun i => b/B i
  have sm : Tendsto u l (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have mean : Tendsto (fun i => (n i:ℝ)*u i) l (𝓝 (b*t)) :=
    (size.const_mul b).congr (fun i => by dsimp [u];ring)
  simpa only [neg_mul] using poisson sm mean

theorem unbounded (grow : Tendsto B l atTop) (size : Tendsto (fun i => (n i:ℝ)/B i) l atTop)
    {b : ℝ} (bp : 0<b) : Tendsto (fun i => (1-b/B i)^(n i)) l (𝓝 0) := by
  have sm := tendsto_const_nhds.div_atTop (a:=b) grow
  have large := size.const_mul_atTop bp
  have hi := tendsto_exp_neg_atTop_nhds_zero.comp large
  apply squeeze_zero' _ _ hi
  all_goals
    filter_upwards [sm.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i tiny
    have pos : 0<1-b/B i := sub_pos.mpr tiny
  · exact pow_nonneg pos.le _
  · change (1-b/B i)^(n i) ≤ exp (-(b*((n i:ℝ)/B i)))
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) (Nat.cast_nonneg (n i))
    rw [←exp_log (pow_pos pos _),log_pow]
    exact exp_le_exp.mpr (h.trans_eq (by ring))

#print axioms poisson
#print axioms finite
#print axioms unbounded

end Green39CatalogueTrialLimit
