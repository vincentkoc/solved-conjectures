import Green51BalancedGraphSamples
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The limiting fraction of sums in square and rectangular binary graphs -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51TypicalGraphDoubles

theorem mean_density_form {s q : ℕ} (hs : 0< s) (hq : 0<q) :
    mean_density s q=1/((s:ℝ)*q)+(1-1/(s:ℝ))*(1-(1-1/(q:ℝ))^(s/2)) := by
  have sq : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
  have qq : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  unfold mean_density mean_total image_center
  rw [Nat.cast_sub (by omega : 1≤ s),Nat.cast_sub (by omega : 1≤q),Nat.cast_one,
    show ((q:ℝ)-1)/q=1-1/(q:ℝ) by field_simp]
  field_simp
  <;> ring

theorem mean_limit {s q : ℕ → ℕ} {z : ℝ} (hs : Tendsto s atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun m => (1-1/(q m:ℝ))^(s m/2)) atTop (𝓝 z)) :
    Tendsto (fun m => mean_density (s m) (q m)) atTop (𝓝 (1-z)) := by
  have si : Tendsto (fun m => (s m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hs)
  have qi : Tendsto (fun m => (q m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq)
  have hc := (si.mul qi).add (((tendsto_const_nhds (x:=(1:ℝ))).sub si).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hr))
  have same : (fun m => mean_density (s m) (q m)) =ᶠ[atTop]
      fun m => (s m:ℝ)⁻¹*(q m:ℝ)⁻¹+(1-(s m:ℝ)⁻¹)*(1-(1-1/(q m:ℝ))^(s m/2)) := by
    filter_upwards [hs.eventually_ge_atTop 1,hq.eventually_ge_atTop 1] with m sm qm
    rw [mean_density_form (by omega) (by omega)]
    simp [one_div,mul_inv_rev,mul_comm]
  exact (show Tendsto _ atTop (𝓝 (1-z)) by simpa using hc).congr' same.symm

theorem balanced_limit :
    Tendsto (fun m : ℕ => mean_density (2^m) (2^m)) atTop (𝓝 (1-Real.exp (-(1/2:ℝ)))) := by
  have grow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply mean_limit grow grow
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (Real.tendsto_one_add_div_pow_exp (-(1/2:ℝ))).comp grow
  apply h.congr'
  filter_upwards with m
  simp only [Function.comp_apply,pow_succ (2:ℕ) m,Nat.mul_div_cancel _ (by decide : 0<2),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem rectangular_limit :
    Tendsto (fun m : ℕ => mean_density (2^(m+1)) (2^m)) atTop (𝓝 (1-Real.exp (-1))) := by
  have grow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply mean_limit ((tendsto_add_atTop_iff_nat 1).mpr grow) grow
  have h := (Real.tendsto_one_add_div_pow_exp (-1:ℝ)).comp grow
  apply h.congr'
  filter_upwards with m
  simp only [Function.comp_apply,pow_succ (2:ℕ) m,Nat.mul_div_cancel _ (by decide : 0<2)]
  congr 1
  ring

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.mean_density_form
#print axioms Green51TypicalGraphDoubles.mean_limit
#print axioms Green51TypicalGraphDoubles.balanced_limit
#print axioms Green51TypicalGraphDoubles.rectangular_limit
