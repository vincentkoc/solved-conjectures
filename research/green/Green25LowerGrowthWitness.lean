import Mathlib

/-! # Stretched exponential colour budgets for a Roth estimate -/

open Asymptotics Filter Real
open scoped Topology

namespace Green25LowerGrowthWitness

noncomputable def budget (b : ℝ) (N : ℕ) : ℝ := exp (log N ^ b)

theorem powers {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x^a ≤ c * x^b := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  filter_upwards [h.eventually_le_const hc, eventually_gt_atTop (0:ℝ)] with x hx hxpos
  rw [neg_sub, rpow_sub hxpos] at hx
  exact (div_le_iff₀ (rpow_pos_of_pos hxpos _)).mp hx

theorem log_scale : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem dominates_log {b : ℝ} (hb : 0 < b) :
    (fun N : ℕ => log (log N)) =o[atTop] budget b := by
  have h := (isLittleO_log_rpow_atTop hb).comp_tendsto log_scale
  apply h.trans_isBigO
  apply IsBigO.of_bound 1
  filter_upwards [log_scale.eventually_ge_atTop 0] with N hN
  change ‖log N ^ b‖ ≤ 1 * ‖exp (log N ^ b)‖
  rw [Real.norm_of_nonneg (rpow_nonneg hN _), Real.norm_of_nonneg (exp_pos _).le, one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem valid {b : ℝ} (hb : b < 1) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ budget b N ∧ budget b N ≤ N := by
  filter_upwards [eventually_ge_atTop 1, log_scale.eventually (powers hb one_pos)]
    with N hN hx
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨one_le_exp (rpow_nonneg (log_nonneg hn) _), ?_⟩
  rw [budget, ← exp_log (lt_of_lt_of_le zero_lt_one hn)] at ⊢
  simpa only [log_exp,exp_le_exp,one_mul,rpow_one] using hx

theorem slower {a b c : ℝ} (ha : 0 < a) (hba : b < a) (hc : 0 < c) :
    budget b =o[atTop] (fun N : ℕ => exp (c * log N ^ a)) := by
  apply Real.isLittleO_exp_comp_exp_comp.mpr
  have htop := (tendsto_rpow_atTop ha).comp log_scale
  apply tendsto_atTop_mono' atTop _ ((tendsto_const_mul_atTop_of_pos (half_pos hc)).mpr htop)
  filter_upwards [log_scale.eventually (powers hba (half_pos hc))] with N hN
  dsimp [Function.comp_def] at *
  linarith

theorem product {k r : ℕ → ℝ} {a b c : ℝ} (ha : 0 < a) (hba : b < a) (hc : 0 < c)
    (hk : k =O[atTop] budget b)
    (hr : r =O[atTop] (fun N : ℕ => (N : ℝ) * exp (-c * log N ^ a))) :
    (fun N => k N * r N) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have h := (hk.trans_isLittleO (slower ha hba hc)).mul_isBigO hr
  apply h.congr_right
  intro N
  simp [neg_mul, exp_neg, mul_left_comm]

end Green25LowerGrowthWitness

#print axioms Green25LowerGrowthWitness.powers
#print axioms Green25LowerGrowthWitness.log_scale
#print axioms Green25LowerGrowthWitness.dominates_log
#print axioms Green25LowerGrowthWitness.valid
#print axioms Green25LowerGrowthWitness.slower
#print axioms Green25LowerGrowthWitness.product
