import Erdos478PowerMomentExceptions

/-! # Comparing the logarithmic cost with a power-scale window tolerance -/
namespace Erdos478.PrimeSpacing
open Real Filter Topology
noncomputable section

theorem uniform_power_scale {u γ : ℝ} (small : 3*u+2*γ<1) (c : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ H : ℕ, (H:ℝ)≤(p:ℝ)^u →
      2*(H:ℝ)^3*(log p)^c ≤ (p:ℝ)*((p:ℝ)^(-γ))^2 := by
  let d := 1-3*u-2*γ
  have dp : 0<d := by dsimp [d];linarith
  have decay := (isLittleO_log_rpow_rpow_atTop c dp).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,decay.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with p hp lim
  intro H hH
  have x : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast (show 1<p by omega))
  change (log (p:ℝ))^c/(p:ℝ)^d<1/2 at lim
  have logsmall : 2*(log (p:ℝ))^c≤(p:ℝ)^d := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos x _)] at lim
    linarith only [lim]
  calc
    _ = (H:ℝ)^3*(2*(log p)^c) := by ring
    _ ≤ ((p:ℝ)^u)^3*(p:ℝ)^d := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 3) logsmall
      (by positivity) (by positivity)
    _ = _ := by
      rw [←Real.rpow_mul_natCast x.le,←Real.rpow_mul_natCast x.le,←Real.rpow_add x]
      conv_rhs => lhs;rw [←Real.rpow_one (p:ℝ)]
      rw [←Real.rpow_add x]
      congr 1
      dsimp [d];ring

#print axioms uniform_power_scale
end
end Erdos478.PrimeSpacing
