import Green51ConvexDensityRate

/-! # An asymptotic dimension for every moving positive density exponent -/

open scoped Pointwise

open Set Filter Topology
namespace Green51ExponentialDensityRate

theorem normalized_antitone {u v : ℝ} (pos : 0≤u) (uv : u≤v) (n : ℕ) :
    normalized_dimension v n≤normalized_dimension u n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast monotone_density (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg uv) (Nat.cast_nonneg n))) (weight_le_one pos n)

theorem moving_rates {h : ℝ} (pos : 0<h) (u : ℕ→ℝ) (lim : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n => normalized_dimension (u n) n) atTop (𝓝 (dimension_rate h)) := by
  have con := (rate_continuous pos).tendsto
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp con).1 a ha)
    let v := h+r/2
    have hv : h<v := by dsimp [v];linarith
    have stay : dist v h<r := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hv)];dsimp [v];linarith
    filter_upwards [(tendsto_order.mp (rate_limit (pos.trans hv).le)).1 a (near stay),
      (tendsto_order.mp lim).2 v hv,(tendsto_order.mp lim).1 0 pos] with n close bound positive
    exact close.trans_le (normalized_antitone positive.le bound.le n)
  · intro a ha
    obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp con).2 a ha)
    let v := h-min r h/2
    have half : 0< min r h := lt_min rp pos
    have hv : v<h := by dsimp [v];linarith
    have vp : 0<v := by dsimp [v];linarith only [min_le_right r h,pos]
    have stay : dist v h<r := by rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hv)];dsimp [v];linarith only [min_le_left r h,rp]
    filter_upwards [(tendsto_order.mp (rate_limit vp.le)).2 a (near stay),(tendsto_order.mp lim).1 v hv] with n close bound
    exact (normalized_antitone vp.le bound.le n).trans_lt close

theorem moving_densities {h : ℝ} (pos : 0<h) (α : ℕ→ℝ) (live : ∀ᶠ n in atTop,0<α n)
    (lim : Tendsto (fun n : ℕ => Real.log (1/α n)/n) atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (Green51.guaranteedMaxCosetDim n (α n):ℝ)/n) atTop (𝓝 (dimension_rate h)) := by
  apply (moving_rates pos _ lim).congr'
  filter_upwards [live,eventually_gt_atTop 0] with n ha hn
  have np : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have eqn : weight (Real.log (1/α n)/n) n=α n := by
    unfold weight
    rw [one_div,Real.log_inv]
    have ex : -(-Real.log (α n)/n)*n=Real.log (α n) := by field_simp <;> ring
    rw [ex,Real.exp_log ha]
  simp only [normalized_dimension,eqn]

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.normalized_antitone
#print axioms Green51ExponentialDensityRate.moving_rates
#print axioms Green51ExponentialDensityRate.moving_densities
