import Erdos478ForecastAtomLevels
import Erdos478ForecastBandProducts

/-! # The mass and largest odds of rare answers on a power band -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights ForecastAtoms
open scoped Classical
noncomputable section

theorem band_rates {a b : ℕ} (ab : a≤b) :
    (∑ l∈forecastBand a b,rate l)=harmonicMass broad b-harmonicMass broad a :=
  sum_sdiff_eq_sub (eligible_mono ab)

theorem odds_bounds {H l : ℕ} (hp : 0<H) (hl : H<l) :
    0≤odds l ∧ odds l≤(H:ℝ)⁻¹ ∧ rate l≤odds l ∧ odds l≤(1+(H:ℝ)⁻¹)*rate l := by
  have pos : (0:ℝ)<H := by exact_mod_cast hp
  have h : (H:ℝ)+1≤l := by exact_mod_cast hl
  have p : (0:ℝ)<l := by linarith
  have d : (0:ℝ)<(l:ℝ)-1 := by linarith
  have inv : ((l:ℝ)-1)⁻¹≤(H:ℝ)⁻¹ := inv_anti₀ pos (by linarith)
  have eq : odds l=((l:ℝ)-1)⁻¹ := by
    rw [odds,rate]
    field_simp
  have prod : odds l=(1+((l:ℝ)-1)⁻¹)*rate l := by rw [eq,rate];field_simp;ring
  refine ⟨eq ▸ inv_nonneg.mpr d.le,eq ▸ inv,?_,?_⟩
  · rw [prod]
    have := mul_nonneg (inv_nonneg.mpr d.le) (rate_nonneg l)
    linarith
  · rw [prod]
    exact mul_le_mul_of_nonneg_right (by linarith only [inv]) (rate_nonneg l)

theorem band_odds_limit (input : countingInput broad (1/3)) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ j in atTop, a j≤b j) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun j => log (a j)/log (b j)) atTop (𝓝 β)) :
    Tendsto (fun j => ∑ l∈forecastBand (a j) (b j),odds l) atTop (𝓝 ((1/3:ℝ)*(-log β))) := by
  have mass := power_band_mass (by norm_num : (0:ℝ)<1/3) input ha hb order hp h1 ratio
  have eq : (fun j => ∑ l∈forecastBand (a j) (b j),rate l) =ᶠ[atTop]
      (fun j => harmonicMass broad (b j)-harmonicMass broad (a j)) := order.mono (fun _ h => band_rates h)
  have low := mass.congr' eq.symm
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ha)
  have high := (inv.const_add 1).mul low
  simp only [add_zero,one_mul] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [ha.eventually_gt_atTop 0] with j positive
    exact sum_le_sum (fun l h => (odds_bounds positive (forecastBand_mem.mp h).2.2.2.1).2.2.1)
  · filter_upwards [ha.eventually_gt_atTop 0] with j positive
    change _≤(1+(a j:ℝ)⁻¹)*(∑ l∈forecastBand (a j) (b j),rate l)
    rw [mul_sum]
    exact sum_le_sum (fun l h => (odds_bounds positive (forecastBand_mem.mp h).2.2.2.1).2.2.2)

#print axioms odds_bounds
#print axioms band_odds_limit
end
end Erdos478.CollisionPatterns
