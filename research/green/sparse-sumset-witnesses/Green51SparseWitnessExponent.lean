import Mathlib

/-! # The exponential rate of a sequence between the subbasis bounds -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51SparseExtraction

theorem logarithmic_size (b : ℕ) (k : ℕ → ℕ)
    (bounds : ∀ᶠ n : ℕ in atTop, 2^(n-b)≤(k n)^2 ∧ (k n-1)^2≤4*n*(n+1)*2^n) :
    Tendsto (fun n : ℕ => log (k n:ℝ)/n) atTop (𝓝 (log 2/2)) := by
  have llog : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have control : ∀ᶠ n : ℕ in atTop,
       log 2/2-((b:ℝ)*log 2/2)/n ≤ log (k n:ℝ)/n ∧
       log (k n:ℝ)/n ≤ log 2/2+(log 64/2)/n+log (n:ℝ)/n := by
    filter_upwards [bounds,eventually_ge_atTop (b+1)] with n hr hn
    have natpos : 1≤n := by omega
    have pos : 0<(n:ℝ) := by exact_mod_cast natpos
    have kp : 0<k n := by
      by_contra! h
      have z : k n=0 := by omega
      have zz:=hr.1
      rw [z] at zz
      simp at zz
    have scaled : (k n)^2≤64*n^2*2^n := by
      by_cases small : k n≤1
      · have one : (k n)^2 ≤ 1 := by simpa using Nat.pow_le_pow_left small 2
        exact one.trans (Nat.succ_le_of_lt (by positivity))
      · have dbl : k n≤2*(k n-1) := by omega
        have first := Nat.pow_le_pow_left dbl 2
        have nn : n+1≤2*n := by omega
        calc (k n)^2 ≤ 4*(k n-1)^2 := by nlinarith only [first]
             _ ≤ 4*(4*n*(n+1)*2^n) := Nat.mul_le_mul_left 4 hr.2
             _ ≤ 4*(4*n*(2*n)*2^n) := by gcongr
             _ ≤ 64*n^2*2^n := by ring_nf;omega
    have bo : (2:ℝ)^(n-b) ≤ (k n:ℝ)^2 := by exact_mod_cast hr.1
    have co : (k n:ℝ)^2 ≤ (64:ℝ)*(n:ℝ)^2*2^n := by exact_mod_cast scaled
    have kl : 0<(k n:ℝ) := by exact_mod_cast kp
    have lh := Real.log_le_log (by positivity) bo
    have uh := Real.log_le_log (by positivity) co
    rw [Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : b≤n)] at lh
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at uh
    norm_num only [Nat.cast_ofNat] at lh uh
    constructor
    · apply (le_div_iff₀ pos).mpr
      field_simp
      nlinarith only [lh]
    · apply (div_le_iff₀ pos).mpr
      field_simp
      nlinarith only [uh]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (control.mono fun _ h => h.1) (control.mono fun _ h => h.2)
  · simpa only [sub_zero] using (tendsto_const_nhds (x:=log 2/2)).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((b:ℝ)*log 2/2))
  · simpa only [add_zero] using ((tendsto_const_nhds (x:=log 2/2)).add
      (tendsto_const_div_atTop_nhds_zero_nat (log 64/2))).add llog

end Green51SparseExtraction

#print axioms Green51SparseExtraction.logarithmic_size
