import Green51ApproximateSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Asymptotic exponential size of the common edit and multiplicity threshold -/

open scoped Pointwise

namespace Green51PopularLayers

open Real Filter
open scoped Topology

theorem log_ratio : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have one := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp grow
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have two : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x:=(1:ℝ)) |>.add inv
  have h := one.mul two
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have non : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change log ((n:ℝ)+1)/((n:ℝ)+1) * (1+1/(n:ℝ)) = _
  field_simp <;> ring

theorem width_ratio : Tendsto (fun n : ℕ => (width n:ℝ)/n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*sqrt (log ((n:ℝ)+1)/n) + 1/n) atTop (𝓝 0) := by
    simpa using ((log_ratio.sqrt.const_mul 2).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)))
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * sqrt ((n:ℝ)*log (n+1)) by positivity)
  change (width n:ℝ) < _ at ceil
  have eq : sqrt ((n:ℝ)*log (n+1)) = (n:ℝ) * sqrt (log ((n:ℝ)+1)/n) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (div_nonneg lp np.le)]
    field_simp
  calc
    _ ≤ (2*sqrt ((n:ℝ)*log (n+1))+1)/n := (div_le_div_iff_of_pos_right np).mpr ceil.le
    _ = _ := by rw [eq]; field_simp

theorem log_reserve :
    Tendsto (fun n : ℕ => log ((reserve n (width n):ℝ)+1)/n) atTop (𝓝 (log 2)) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have lower : Tendsto (fun n : ℕ => (1-(width n:ℝ)/n)*log 2 -
      log 4 / n - 2*(log ((n:ℝ)+1)/n)) atTop (𝓝 (log 2)) := by
    simpa only [sub_zero,zero_mul,mul_zero,one_mul,div_eq_mul_inv,one_mul] using
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub width_ratio).mul_const (log 2)).sub
        (inv.const_mul (log 4))).sub (log_ratio.const_mul 2)
  have upper : Tendsto (fun n : ℕ => log 2 + log 2 / n) atTop (𝓝 (log 2)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=log 2)).add (inv.const_mul (log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let w := width n
    let J := reserve n w
    have raw := Nat.lt_mul_div_succ (2^(n-w)) (show 0 < 4*(n+1)^2 by positivity)
    change 2^(n-w) < 4*(n+1)^2*(J+1) at raw
    have rx := (Nat.cast_lt (α:=ℝ)).mpr raw
    push_cast at rx
    have logx := Real.log_le_log (by positivity) rx.le
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at logx
    have cast : (n:ℝ) - w ≤ (n-w:ℕ) := by
      by_cases nw : w ≤ n
      · rw [Nat.cast_sub nw]
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        simp only [Nat.cast_zero]; exact sub_nonpos.mpr (by exact_mod_cast (show n ≤ w by omega))
    change _ ≤ log ((J:ℝ)+1)/n
    change _ * log 2 - _ - _ ≤ _
    field_simp
    norm_num1 at logx
    dsimp only [w] at cast logx ⊢
    nlinarith [mul_le_mul_of_nonneg_right cast (show 0 ≤ log 2 by positivity)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have r : reserve n (width n) ≤ 2^n :=
      (Nat.div_le_self ..).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    have powpos : 0 < 2^n := by positivity
    have lim : reserve n (width n) + 1 ≤ 2^(n+1) := by rw [pow_succ]; omega
    have cast := (Nat.cast_le (α:=ℝ)).mpr lim
    push_cast at cast
    have le := Real.log_le_log (by positivity) cast
    rw [Real.log_pow] at le
    field_simp
    push_cast at le
    linarith

end Green51PopularLayers

#print axioms Green51PopularLayers.log_ratio
#print axioms Green51PopularLayers.width_ratio
#print axioms Green51PopularLayers.log_reserve
