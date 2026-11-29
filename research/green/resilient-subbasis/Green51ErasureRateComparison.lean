import Mathlib

/-! # The normalized cost of a varying erasure budget -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51SparseReliability

theorem adjusted_exponent (b : ℕ) (k t : ℕ → ℕ)
    (bounds : ∀ᶠ n : ℕ in atTop, 2^(n-b)*(t n+1)≤(k n)^2 ∧
      (k n)^2≤512*n^2*(t n+1)*2^n) :
    Tendsto (fun n : ℕ => log (k n:ℝ)/n - log ((t n:ℝ)+1)/(2*n))
      atTop (𝓝 (log 2/2)) := by
  have llog : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have control : ∀ᶠ n : ℕ in atTop,
       log 2/2-((b:ℝ)*log 2/2)/n ≤ log (k n:ℝ)/n-log ((t n:ℝ)+1)/(2*n) ∧
       log (k n:ℝ)/n-log ((t n:ℝ)+1)/(2*n) ≤ log 2/2+(log 512/2)/n+log (n:ℝ)/n := by
    filter_upwards [bounds,eventually_ge_atTop (b+1)] with n hr hn
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have kp : 0<k n := by
      by_contra! h
      have z : k n=0 := by omega
      have ge := hr.1
      rw [z] at ge
      simp at ge
    have bo : (2:ℝ)^(n-b)*((t n:ℝ)+1) ≤ (k n:ℝ)^2 := by exact_mod_cast hr.1
    have co : (k n:ℝ)^2 ≤ (512:ℝ)*(n:ℝ)^2*((t n:ℝ)+1)*2^n := by exact_mod_cast hr.2
    have kl : 0<(k n:ℝ) := by exact_mod_cast kp
    have lh := Real.log_le_log (by positivity) bo
    have uh := Real.log_le_log (by positivity) co
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : b≤n)] at lh
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow] at uh
    norm_num only [Nat.cast_ofNat] at lh uh
    constructor <;> field_simp <;> nlinarith only [lh,uh]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (control.mono fun _ h => h.1) (control.mono fun _ h => h.2)
  · simpa only [sub_zero] using (tendsto_const_nhds (x:=log 2/2)).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((b:ℝ)*log 2/2))
  · simpa only [add_zero] using ((tendsto_const_nhds (x:=log 2/2)).add
      (tendsto_const_div_atTop_nhds_zero_nat (log 512/2))).add llog

end Green51SparseReliability

#print axioms Green51SparseReliability.adjusted_exponent
