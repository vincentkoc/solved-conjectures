import Erdos478ForecastListCutoffs
import Erdos478ForecastBandPoisson

/-! # Polynomial list size charged against multiple rare positions -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real Finset
noncomputable section

theorem power_list_fee {α β : ℝ} (hp : 0<β) (m : ℕ) (gap : α<β*(m:ℝ)) {L : ℕ → ℕ}
    (size : ∀ᶠ J : ℕ in atTop, (L J:ℝ)≤(J:ℝ)^α) :
    Tendsto (fun J => (L J:ℝ)*((listCut β J:ℝ)⁻¹)^m) atTop (𝓝 0) := by
  have grow := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r : Tendsto (fun J : ℕ => (listCut β J:ℝ)/(J:ℝ)^β) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp grow
  have van := (tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper := van.div (r.pow m) (by simp)
  rw [zero_div] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [size,eventually_gt_atTop 0] with J budget positive
    have p : 0<(J:ℝ) := by exact_mod_cast positive
    change _≤(J:ℝ)^(-(β*(m:ℝ)-α))/(((listCut β J:ℝ)/(J:ℝ)^β)^m)
    rw [neg_sub,rpow_sub p,rpow_mul p.le,rpow_natCast,div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero m (rpow_pos_of_pos p β).ne'),inv_pow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right budget (by positivity)

theorem poisson_below_lt_one {β : ℝ} (hp : 0<β) (h1 : β<1) (m : ℕ) : poissonBelow β m<1 := by
  let μ := intensity β
  have pos : 0<μ := mul_pos (by norm_num) (neg_pos.mpr (log_neg hp h1))
  have base : β^(1/3:ℝ)=exp (-μ) := by rw [rpow_def_of_pos hp];congr 1;dsimp [μ,intensity];ring
  have series := sum_le_exp_of_nonneg pos.le (m+1)
  rw [sum_range_succ] at series
  have term : 0<μ^m/(m.factorial:ℝ) := by positivity
  have lt : (∑ h∈range m,μ^h/(h.factorial:ℝ))<exp μ := by linarith only [series,term]
  unfold poissonBelow poissonLevel
  rw [← mul_sum,base]
  have bound := mul_lt_mul_of_pos_left lt (exp_pos (-μ))
  rwa [← exp_add,neg_add_cancel,exp_zero] at bound

#print axioms power_list_fee
#print axioms poisson_below_lt_one
end
end Erdos478.CollisionPatterns
