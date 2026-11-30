import Green53LogRadiusEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The relative loss from rounding the logarithmic bound -/

open scoped Pointwise

open Filter Topology
namespace Green53GrowingRadiusCodimension
open scoped Classical

theorem relative_bits :
    Tendsto (fun s : ℕ => (bit_length s:ℝ)/s) atTop (𝓝 0) := by
  have lo : Tendsto (fun x : ℝ => Real.logb 2 x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 (by norm_num)
  have lin := lo.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have inv : Tendsto (fun s : ℕ => 1/(s:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  apply squeeze_zero (fun s => by positivity) _ (by simpa only [Function.comp_apply,add_zero] using lin.add inv)
  intro s
  rw [bit_length,Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add (div_le_div_of_nonneg_right (Real.natLog_le_logb s 2) (Nat.cast_nonneg s)) le_rfl

theorem budget_ratio {K s : ℕ} (hk : 0<K) (hs : 3≤ s) (d : ℕ)
    (lo : codimension_budget K s≤d) (hi : d≤K*s) :
    1-(bit_length s:ℝ)/s≤(d:ℝ)/((K:ℝ)*s) ∧ (d:ℝ)/((K:ℝ)*s)≤1 := by
  have ks : 0<(K:ℝ)*s := by
    have sp : 0<s := by omega
    exact mul_pos (by exact_mod_cast hk) (by exact_mod_cast sp)
  have lr : (K:ℝ)*((s:ℝ)-bit_length s)≤d := by
    have ln : ((K*(s-bit_length s):ℕ):ℝ)≤d := by exact_mod_cast lo
    simpa [Nat.cast_sub (bit_length_bounds hs).1.le] using ln
  have hr : (d:ℝ)≤(K:ℝ)*s := by exact_mod_cast hi
  refine ⟨(le_div_iff₀ ks).mpr ?_,(div_le_one ks).mpr hr⟩
  have sn : (s:ℝ)≠0 := by exact_mod_cast (by omega : s≠0)
  rw [show (1-(bit_length s:ℝ)/s)*((K:ℝ)*s)=(K:ℝ)*(s-bit_length s) by field_simp <;> ring]
  exact lr

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.relative_bits
#print axioms Green53GrowingRadiusCodimension.budget_ratio
