import Erdos478CalibratedWindowLoss
import Erdos478UniformWindowImages

/-! Choosing a physical width for the two-fifths range of worst-start windows. -/
namespace Erdos478.EndpointSpacing
open Real Filter Topology PrimeSpacing LocalSpacing WindowAverage
noncomputable section

theorem power_calibration {v : ℝ} (small : 5*v<1) (c : ℝ) :
    ∀ᶠ p : ℕ in atTop, ((p:ℝ)^v)^5*(log p)^c≤p := by
  have decay := (isLittleO_log_rpow_rpow_atTop c (by linarith : 0<1-5*v)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,decay.eventually_lt_const (by norm_num : (0:ℝ)<1)] with p hp e
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  change (log (p:ℝ))^c/(p:ℝ)^(1-5*v)<1 at e
  have l : (log (p:ℝ))^c≤(p:ℝ)^(1-5*v) := by simpa using (div_lt_iff₀ (rpow_pos_of_pos pp _)).mp e |>.le
  calc
    _ ≤ ((p:ℝ)^v)^5*(p:ℝ)^(1-5*v) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by rw [←Real.rpow_mul_natCast pp.le,←Real.rpow_add pp];norm_num;ring_nf;simp

theorem rate_absorption {u v γ : ℝ} (h₁ : γ<v) (h₂ : u+γ<2*v) :
    ∀ᶠ p : ℕ in atTop, 8*(p:ℝ)^(γ-v)+20*(p:ℝ)^(u+γ-2*v)≤1 := by
  have a := (tendsto_rpow_neg_atTop (by linarith : 0<v-γ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := (tendsto_rpow_neg_atTop (by linarith : 0<2*v-u-γ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have d := (a.const_mul 8).add (b.const_mul 20)
  simp only [mul_zero,add_zero] at d
  filter_upwards [d.eventually_le_const (by norm_num : (0:ℝ)<1)] with p hp
  simpa only [Function.comp_apply,neg_sub,show -(2*v-u-γ)=u+γ-2*v by ring] using hp

theorem small_window_errors {u v γ : ℝ} {p H : ℕ} (pp : (0:ℝ)<p)
    (size : (H:ℝ)≤(p:ℝ)^u)
    (rate : 8*(p:ℝ)^(γ-v)+20*(p:ℝ)^(u+γ-2*v)≤1) :
    8*(H:ℝ)/(p:ℝ)^v+20*(H/(p:ℝ)^v)^2≤H*(p:ℝ)^(-γ) := by
  have pv := Real.rpow_pos_of_pos pp v
  have pg := Real.rpow_pos_of_pos pp γ
  have x : (p:ℝ)^(γ-v)=(p:ℝ)^γ/(p:ℝ)^v := Real.rpow_sub pp _ _
  have y : (p:ℝ)^(u+γ-2*v)=(p:ℝ)^u*(p:ℝ)^γ/((p:ℝ)^v)^2 := by
    rw [Real.rpow_sub pp,Real.rpow_add pp,show 2*v=v*(2:ℕ) by norm_num;ring,Real.rpow_mul_natCast pp.le]
  rw [x,y] at rate
  rw [Real.rpow_neg pp.le,←div_eq_mul_inv,le_div_iff₀ pg]
  have hh := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg H (α:=ℝ))
  field_simp [pv.ne'] at rate ⊢
  nlinarith only [mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg H (α:=ℝ)),
    mul_le_mul_of_nonneg_right hh pg.le]

#print axioms power_calibration
#print axioms rate_absorption
#print axioms small_window_errors
end
end Erdos478.EndpointSpacing
