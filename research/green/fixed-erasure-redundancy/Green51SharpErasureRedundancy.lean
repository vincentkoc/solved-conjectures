import Green51MinimumResilientShearLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Sharp logarithmic overhead at each fixed erasure budget -/

open scoped Pointwise

open Filter Real Green51ShortErasureBudgets
open scoped Topology

namespace Green51FixedErasureRedundancy

theorem real_lower {s : ℕ} (pos : 0<s) (r : ℕ) :
    (r:ℝ)*logb 2 s-logb 2 r.factorial≤(width s (2*r):ℝ)-s := by
  have good := width_feasible s (2*r)
  have le := ((matrix_iff_checks _ _ _).mp good).1
  have h := information_bound pos good
  have real_h : (s:ℝ)^r≤(r.factorial:ℝ)*(2:ℝ)^(width s (2*r)-s) := by exact_mod_cast h
  have hs : 0<(s:ℝ) := by exact_mod_cast pos
  have fac : 0<(r.factorial:ℝ) := by positivity
  have bound := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<(s:ℝ)^r) real_h
  rw [logb_mul fac.ne' (by positivity),logb_pow,logb_pow,Nat.cast_sub le] at bound
  norm_num at bound
  linarith

theorem log_ratio : Tendsto (fun s : ℕ => logb 2 s/(s:ℝ)) atTop (𝓝 0) := by
  have raw : Tendsto (fun s : ℕ => log (s:ℝ)/(s:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have scale := raw.div_const (log 2)
  apply (show Tendsto (fun s : ℕ => (log (s:ℝ)/(s:ℝ))/log 2) atTop (𝓝 0) by simpa using scale).congr
  intro s
  rw [logb];ring

theorem eventual_room (r : ℕ) : ∀ᶠ s : ℕ in atTop,r*(Nat.log 2 s+2) ≤ s := by
  have gn : Tendsto (fun s : ℕ => (s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : Tendsto (fun s : ℕ => (r:ℝ)*(logb 2 s+2)/s) atTop (𝓝 0) := by
    have h := (log_ratio.add (gn.inv_tendsto_atTop.const_mul 2)).const_mul (r:ℝ)
    apply (show Tendsto (fun s : ℕ => (r:ℝ)*(logb 2 s/s+2*(s:ℝ)⁻¹)) atTop (𝓝 0) by simpa using h).congr
    intro s
    ring
  filter_upwards [small.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop 1] with s h hs
  have pos : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have ub : (r:ℝ)*(logb 2 s+2)<s := by simpa using (div_lt_iff₀ pos).mp h
  have hlog : (Nat.log 2 s:ℝ)≤logb 2 s := by exact_mod_cast Real.natLog_le_logb s 2
  have low : (r:ℝ)*((Nat.log 2 s:ℝ)+2)≤(r:ℝ)*(logb 2 s+2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
  exact_mod_cast low.trans ub.le

theorem fixed_redundancy (r : ℕ) : ∀ᶠ s : ℕ in atTop,
    (r:ℝ)*logb 2 s-logb 2 r.factorial≤(width s (2*r):ℝ)-s ∧
      (width s (2*r):ℝ)-s≤(r:ℝ)*logb 2 s+2*r := by
  filter_upwards [eventual_room r,eventually_ge_atTop 1] with s room hs
  refine ⟨real_lower (by omega) r,?_⟩
  have ub : (width s (2*r):ℝ) ≤ s+(r:ℝ)*((Nat.log 2 s:ℕ)+2:ℝ) := by exact_mod_cast near_width s r room
  have hlog : (Nat.log 2 s:ℝ)≤logb 2 s := by exact_mod_cast Real.natLog_le_logb s 2
  have low : (r:ℝ)*((Nat.log 2 s:ℝ)+2)≤(r:ℝ)*(logb 2 s+2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
  nlinarith only [ub,low]

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.real_lower
#print axioms Green51FixedErasureRedundancy.log_ratio
#print axioms Green51FixedErasureRedundancy.eventual_room
#print axioms Green51FixedErasureRedundancy.fixed_redundancy
