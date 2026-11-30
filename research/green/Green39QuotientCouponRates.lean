import Green39QuotientCouponScales

/-! # Shifted Bernoulli and fixed-size limits for a quotient with equally sized fibres -/

open Real Filter Topology Green39QuotientCouponScales Green39RareCellLimit
open Green39CouponWindowScale

namespace Green39QuotientCouponRates

variable {q d k : ℕ → ℕ} {c : ℝ}

theorem empty_limit (W : Window q d k c) (s : ℝ) :
    Tendsto (fun j => (q j:ℝ)*(1-inclusion s (q j) (d j) (k j))^(d j)) atTop (𝓝 (exp (-c))) := by
  apply misses
  · filter_upwards [size_range W s] with j ⟨qp,dp,up,_,half⟩
    exact ⟨qp,(div_pos up dp).le,half⟩
  · apply (centered W s).congr'
    filter_upwards [size_range W s] with j ⟨_,dp,_⟩
    dsimp [inclusion]
    field_simp
  · have v := log_weight W s 2 0
    apply squeeze_zero' _ _ (by simpa only [pow_zero,mul_one] using v)
    · filter_upwards [size_range W s] with j ⟨_,dp,_⟩
      exact mul_nonneg dp.le (sq_nonneg _)
    · filter_upwards [W.size,size_range W s] with j dq ⟨qp,dp,_⟩
      have cmp := div_le_div_of_nonneg_left (sq_nonneg (density s (q j) (k j))) qp (by exact_mod_cast dq : (q j:ℝ) ≤ d j)
      dsimp [inclusion]
      calc
        (d j:ℝ)*(density s (q j) (k j)/d j)^2 = (density s (q j) (k j))^2/d j := by field_simp
        _ ≤ _ := cmp

theorem all_hit_limit (W : Window q d k c) (s : ℝ) :
    Tendsto (fun j => (1-(1-inclusion s (q j) (d j) (k j))^(d j))^(q j)) atTop (𝓝 (exp (-exp (-c)))) := by
  have miss := empty_limit W s
  have vanish := miss.div_atTop (tendsto_natCast_atTop_atTop.comp W.index)
  apply all_hit _ _ miss
  · filter_upwards [size_range W s] with j ⟨_,_,_,_,cap⟩
    exact pow_nonneg (by linarith only [cap]) _
  · apply vanish.congr'
    filter_upwards [size_range W s] with j ⟨qp,_⟩
    simp only [Function.comp_apply]
    field_simp [qp.ne']

theorem transfer_error (W : Window q d k c) (s : ℝ) :
    Tendsto (fun j => ((q j*d j:ℕ):ℝ)*inclusion s (q j) (d j) (k j)/
      (displacement (q j))^2) atTop (𝓝 0) := by
  apply (log_weight W s 1 2).congr'
  filter_upwards [size_range W s] with j ⟨qp,dp,_,lp,_⟩
  dsimp [inclusion,displacement]
  push_cast
  field_simp

theorem two_miss (W : Window q d k c) :
    Tendsto (fun j => (q j:ℝ)*exp (-(2*(k j:ℝ)/(q j)))) atTop (𝓝 0) := by
  have one := (continuous_exp.tendsto _).comp W.center.neg
  have two := (one.mul one).div_atTop (tendsto_natCast_atTop_atTop.comp W.index)
  apply two.congr'
  filter_upwards [size_range W (0:ℝ)] with j ⟨qp,_⟩
  change exp (-((k j:ℝ)/q j-log (q j)))*exp (-((k j:ℝ)/q j-log (q j)))/(q j)=_
  rw [show -((k j:ℝ)/q j-log (q j))=log (q j)-(k j:ℝ)/q j by ring,exp_sub,exp_log qp]
  rw [show -(2*(k j:ℝ)/(q j))= -((k j:ℝ)/q j+(k j:ℝ)/q j) by ring,exp_neg,exp_add]
  field_simp

#print axioms empty_limit
#print axioms all_hit_limit
#print axioms transfer_error
#print axioms two_miss

end Green39QuotientCouponRates
