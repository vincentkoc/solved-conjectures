import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! An integral coefficient height that eventually absorbs every fixed
constant, while its s-dimensional volume is below p/log p. -/
namespace Erdos478.DoublingErasures
open Filter Topology Real
noncomputable section

def coefficientRoot (s p : ℕ) : ℕ := ⌈(p:ℝ)^(((s:ℝ)+1)⁻¹)⌉₊

private theorem root_power (s p : ℕ) : ((p:ℝ)^(((s:ℝ)+1)⁻¹))^(s+1)=(p:ℝ) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),Nat.cast_succ,
    inv_mul_cancel₀ (by positivity : (s:ℝ)+1≠0),Real.rpow_one]

theorem coefficient_root_covers (s p : ℕ) : p≤(coefficientRoot s p)^(s+1) := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (Nat.le_ceil ((p:ℝ)^(((s:ℝ)+1)⁻¹))) (s+1)
  rw [root_power] at h
  change (p:ℝ)≤(coefficientRoot s p:ℝ)^(s+1) at h
  exact_mod_cast h

theorem coefficient_root_grows (s : ℕ) : Tendsto (coefficientRoot s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_gt_atTop (k^(s+1))] with p large
  have root := coefficient_root_covers s p
  by_contra! below
  exact (large.trans_le root).not_ge (Nat.pow_le_pow_left below.le _)

theorem coefficient_volume_limit (s : ℕ) :
    Tendsto (fun p : ℕ => ((coefficientRoot s p:ℝ)^s)*log p/p) atTop (𝓝 0) := by
  let a : ℝ := ((s:ℝ)+1)⁻¹
  have ap : 0<a := by dsimp [a];positivity
  have low := (isLittleO_log_rpow_atTop ap).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have high := low.const_mul ((2:ℝ)^s)
  rw [mul_zero] at high
  apply squeeze_zero' _ _ high
  · filter_upwards [eventually_ge_atTop 1] with p pos
    exact div_nonneg (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast pos))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with p pos
    let r := (p:ℝ)^a
    have rp : 0<r := rpow_pos_of_pos (by exact_mod_cast (show 0<p by omega)) _
    have one : 1≤r := Real.one_le_rpow (by exact_mod_cast pos) ap.le
    have cap : (coefficientRoot s p:ℝ)≤2*r :=
      (Nat.ceil_lt_add_one rp.le).le.trans (by linarith)
    have eq : r^(s+1)=(p:ℝ) := root_power s p
    change ((coefficientRoot s p:ℝ)^s)*log p/p≤2^s*(log p/r)
    calc
      _≤(2*r)^s*log p/p := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) cap _) (log_nonneg (by exact_mod_cast pos))) (Nat.cast_nonneg _)
      _=_ := by
        rw [←eq,mul_pow,pow_succ]
        field_simp
end
#print axioms coefficient_root_covers
#print axioms coefficient_root_grows
#print axioms coefficient_volume_limit
end Erdos478.DoublingErasures
