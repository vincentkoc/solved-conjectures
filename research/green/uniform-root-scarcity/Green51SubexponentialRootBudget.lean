import Green51UniformSizeBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Bounding the cost of the smaller root fibre uniformly in the outside size -/

open scoped Pointwise

namespace Green51RootScarcity
open Filter Real
open scoped Topology

theorem overhead_rate : Tendsto (fun k : ℕ => Real.log (overhead k)/(k:ℝ)) atTop (𝓝 0) := by
  have grow : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have decay := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp grow
  have upper := decay.const_mul 20
  simp only [mul_zero] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤ overhead k from Nat.one_le_pow _ _ (by omega)))) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have kp : 0<(k:ℝ) := by exact_mod_cast (show 0< k by omega)
    have k2 : (2:ℝ)≤ k := by exact_mod_cast hk
    have sqrtk : (k.sqrt:ℝ)≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le k)
    have one : (1:ℝ)≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤ k by linarith)
    have logpos : 0≤ Real.log (k:ℝ) := Real.log_nonneg (by linarith)
    have logs : Real.log ((k:ℝ)+1)≤2*Real.log k := by
      have h := Real.log_le_log (by positivity : (0:ℝ)<k+1) (by nlinarith : (k:ℝ)+1≤(k:ℝ)^2)
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have cost : (2*(k.sqrt:ℝ)+8)*Real.log ((k:ℝ)+1)≤(10*Real.sqrt k)*(2*Real.log k) :=
      mul_le_mul (by linarith) logs (Real.log_nonneg (by linarith)) (by positivity)
    have root : Real.sqrt k*(Real.sqrt k)=k := by rw [←sq,Real.sq_sqrt kp.le]
    change Real.log (overhead k)/(k:ℝ)≤20*(Real.log (k:ℝ)/(k:ℝ)^(1/2:ℝ))
    rw [←Real.sqrt_eq_rpow]
    have id : 20*(Real.log k/Real.sqrt k)=(10*Real.sqrt k)*(2*Real.log k)/(k:ℝ) := by
      field_simp
      nlinarith only [congrArg (fun x : ℝ => 20*Real.log k*x) root]
    rw [id]
    apply div_le_div_of_nonneg_right _ kp.le
    unfold overhead
    push_cast
    rw [Real.log_pow]
    push_cast
    exact cost

theorem eventual_discount {c : ℝ} (hc : c< Real.log 2/4) :
    ∀ᶠ k : ℕ in atTop, (overhead k:ℝ)*Real.exp (c*k)≤(2:ℝ)^(k-3*k/4) := by
  have h := overhead_rate.eventually_lt_const (show (0:ℝ)< Real.log 2/4-c by linarith)
  filter_upwards [h,eventually_ge_atTop 1] with k hk kp
  have pos : 0<(k:ℝ) := by exact_mod_cast kp
  have b := (div_lt_iff₀ pos).mp hk
  have gap : (k:ℝ)≤4*(↑(k-3*k/4):ℝ) := by exact_mod_cast (show k≤4*(k-3*k/4) by omega)
  have lg : 0≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have v := mul_le_mul_of_nonneg_right gap lg
  have hx : 0<(overhead k:ℝ) := by unfold overhead; positivity
  rw [←Real.exp_log hx,←Real.exp_add,←Real.exp_log (by positivity : (0:ℝ)<2^(k-3*k/4)),Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith

end Green51RootScarcity

#print axioms Green51RootScarcity.overhead_rate
#print axioms Green51RootScarcity.eventual_discount
