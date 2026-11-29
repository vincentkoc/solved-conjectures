import Green51DoubleLogComparison

/-! # Exponential rates of the colour count and polynomial factors -/

open scoped Pointwise

open Real Filter
open scoped Topology
namespace Green51PartitionFailure

theorem rate_product {f g : ℕ → ℝ} {a b : ℝ} (pos : ∀ᶠ n in atTop,0<f n ∧ 0<g n)
    (hf : Tendsto (fun n : ℕ => log (f n)/(n:ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun n : ℕ => log (g n)/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => log (f n*g n)/(n:ℝ)) atTop (𝓝 (a+b)) := by
  apply (hf.add hg).congr'
  filter_upwards [pos] with n hn
  simp only [Pi.add_apply,log_mul hn.1.ne' hn.2.ne',add_div]

theorem rate_quotient {f g : ℕ → ℝ} {a b : ℝ} (pos : ∀ᶠ n in atTop,0<f n ∧ 0<g n)
    (hf : Tendsto (fun n : ℕ => log (f n)/(n:ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun n : ℕ => log (g n)/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => log (f n/g n)/(n:ℝ)) atTop (𝓝 (a-b)) := by
  apply (hf.sub hg).congr'
  filter_upwards [pos] with n hn
  simp only [Pi.sub_apply,log_div hn.1.ne' hn.2.ne',sub_div]

theorem rate_polynomial (c : ℝ) (hc : 0<c) (b : ℕ) :
    Tendsto (fun n : ℕ => log (c*((n:ℝ)+1)^b)/(n:ℝ)) atTop (𝓝 0) := by
  have raw : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have shifted : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    have upper := (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add raw
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ)) tendsto_const_nhds
      (show Tendsto (fun n : ℕ => log 2/n+log (n:ℝ)/n) atTop (𝓝 0) by simpa only [add_zero] using upper)
    · exact Eventually.of_forall (fun (n : ℕ) => div_nonneg (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤n+1)) (by positivity))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ)≤n := by exact_mod_cast hn
      rw [←add_div,←log_mul (by norm_num) (by positivity)]
      exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)
  have h := (tendsto_const_div_atTop_nhds_zero_nat (log c)).add (shifted.const_mul (b:ℝ))
  apply (show Tendsto (fun n : ℕ => log c/n+(b:ℝ)*(log ((n:ℝ)+1)/n)) atTop (𝓝 0) from
    by simpa only [mul_zero,add_zero] using h).congr'
  filter_upwards with n
  rw [log_mul hc.ne' (by positivity),log_pow,add_div,mul_div_assoc]

theorem colour_scale (L : ℕ → ℕ) (b : ℝ) (pos : ∀ᶠ n in atTop,0<L n)
    (rate : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => log ((2:ℝ)^n/(L n:ℝ)^2)/n) atTop (𝓝 (log 2-2*b)) := by
  apply (show Tendsto (fun n : ℕ => log 2-2*(log (L n:ℝ)/n)) atTop (𝓝 (log 2-2*b)) from
    tendsto_const_nhds.sub (rate.const_mul 2)).congr'
  filter_upwards [pos,eventually_ge_atTop 1] with n hp hn
  have lp : 0<(L n:ℝ) := by exact_mod_cast hp
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  have nr : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  push_cast
  field_simp
  <;> ring

end Green51PartitionFailure

#print axioms Green51PartitionFailure.rate_product
#print axioms Green51PartitionFailure.rate_quotient
#print axioms Green51PartitionFailure.rate_polynomial
#print axioms Green51PartitionFailure.colour_scale
