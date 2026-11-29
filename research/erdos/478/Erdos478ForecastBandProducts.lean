import Erdos478MovingForecastCutoffs
import Erdos478SelectedPowerBandMass

/-! # The limiting Euler product for eligible factorial-collision lengths -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights
open scoped Classical
noncomputable section

def forecastBand (H J : ℕ) := eligible J \ eligible H

theorem forecastBand_mem {H J l : ℕ} :
    l∈forecastBand H J ↔ l.Prime ∧ broad l ∧ 3<l ∧ H<l ∧ l≤J := by
  rw [forecastBand,Finset.mem_sdiff,eligible_mem,eligible_mem]
  constructor
  · rintro ⟨⟨p,b,k,j⟩,u⟩
    exact ⟨p,b,k,lt_of_not_ge (fun le => u ⟨p,b,k,le⟩),j⟩
  · rintro ⟨p,b,k,h,j⟩
    exact ⟨⟨p,b,k,j⟩,fun u => h.not_ge u.2.2.2⟩

def forecastProduct (H J : ℕ) : ℝ := ∏ l∈forecastBand H J, (1-(l:ℝ)⁻¹)

private theorem factor_bounds {a b : ℝ} (hb : 0<b) (h : b+1≤a) :
    -(1+b⁻¹)*a⁻¹≤log (1-a⁻¹) ∧ log (1-a⁻¹)≤ -a⁻¹ := by
  have a1 : 1<a := by linarith
  have ap : 0<a := by linarith
  have q : 0<1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ a1)
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos q)
    calc
      _ = -(b+1)/(a*b) := by field_simp
      _ ≤ -1/(a-1) := by
        rw [div_le_div_iff₀ (mul_pos ap hb) (sub_pos.mpr a1)]
        nlinarith only [h]
      _ = 1-(1-a⁻¹)⁻¹ := by field_simp [ap.ne',(sub_pos.mpr a1).ne',q.ne']; ring
  · linarith only [log_le_sub_one_of_pos q]

theorem band_log_product {H J : ℕ} (hH : 0<H) (hJ : H≤J) :
    -(1+(H:ℝ)⁻¹)*(harmonicMass broad J-harmonicMass broad H)≤log (forecastProduct H J) ∧
    log (forecastProduct H J)≤ -(harmonicMass broad J-harmonicMass broad H) := by
  have h (l) (hl : l∈forecastBand H J) :=
    factor_bounds (b:=(H:ℝ)) (a:=(l:ℝ)) (by exact_mod_cast hH)
      (by exact_mod_cast (forecastBand_mem.mp hl).2.2.2.1)
  have eq : (∑ l∈forecastBand H J, (l:ℝ)⁻¹)=harmonicMass broad J-harmonicMass broad H :=
    sum_sdiff_eq_sub (eligible_mono hJ)
  rw [← eq,forecastProduct,log_prod]
  · constructor
    · rw [mul_sum]
      exact sum_le_sum (fun l hl => (h l hl).1)
    · rw [← sum_neg_distrib]
      exact sum_le_sum (fun l hl => (h l hl).2)
  · intro l hl
    have lt : (1:ℝ)<l := by exact_mod_cast (forecastBand_mem.mp hl).1.one_lt
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ lt)).ne'

theorem forecast_product_limit (input : countingInput broad (1/3)) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop, a n≤b n) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun n => log (a n)/log (b n)) atTop (𝓝 β)) :
    Tendsto (fun n => forecastProduct (a n) (b n)) atTop (𝓝 (β^(1/3:ℝ))) := by
  have m := power_band_mass (by norm_num : (0:ℝ)<1/3) input ha hb order hp h1 ratio
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ha)
  have down := ((inv.const_add 1).neg).mul m
  have up := m.neg
  rw [add_zero,neg_one_mul] at down
  have loglim := tendsto_of_tendsto_of_tendsto_of_le_of_le' down up
    ((ha.eventually_gt_atTop 0).and order |>.mono (fun _ h => (band_log_product h.1 h.2).1))
    ((ha.eventually_gt_atTop 0).and order |>.mono (fun _ h => (band_log_product h.1 h.2).2))
  have fin := continuous_exp.continuousAt.tendsto.comp loglim
  rw [rpow_def_of_pos hp]
  convert fin.congr' _ using 1
  · congr 2
    ring
  · filter_upwards with n
    apply exp_log
    apply prod_pos
    intro l hl
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (forecastBand_mem.mp hl).1.one_lt)

#print axioms forecastBand_mem
#print axioms band_log_product
#print axioms forecast_product_limit
end
end Erdos478.CollisionPatterns
