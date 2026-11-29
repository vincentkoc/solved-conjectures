import Erdos478ForecastBandOdds
import Erdos478SparseCoefficientLimits

/-! # The Poisson comparison law in logarithmic bands of eligible gap lengths -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights ForecastAtoms
open scoped Classical
noncomputable section

def intensity (β : ℝ) : ℝ := (1/3)*(-log β)

def poissonLevel (β : ℝ) (h : ℕ) : ℝ :=
  β^(1/3:ℝ)*(intensity β^h/(h.factorial:ℝ))

def poissonBelow (β : ℝ) (m : ℕ) : ℝ := ∑ h∈range m,poissonLevel β h

theorem poisson_level_limit (input : countingInput broad (1/3)) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ j in atTop, a j≤b j) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun j => log (a j)/log (b j)) atTop (𝓝 β)) (h : ℕ) :
    Tendsto (fun j => level (forecastBand (a j) (b j)) h) atTop (𝓝 (poissonLevel β h)) := by
  let band (j) := forecastBand (a j) (b j)
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ha)
  have rates : ∀ᶠ j in atTop, ∀ i∈band j, 0≤odds i ∧ odds i≤(a j:ℝ)⁻¹ := by
    filter_upwards [ha.eventually_gt_atTop 0] with j pos
    intro i hi
    have v := odds_bounds pos (forecastBand_mem.mp hi).2.2.2.1
    exact ⟨v.1,v.2.1⟩
  have mass := band_odds_limit input ha hb order hp h1 ratio
  have coeff := SparseBand.coefficient_limit odds band (fun j => (a j:ℝ)⁻¹) rates mass inv h
  have prod := forecast_product_limit input ha hb order hp h1 ratio
  apply (prod.mul coeff).congr
  intro j
  exact (level_eq (band j) h (fun i hi => (forecastBand_mem.mp hi).1.one_lt)).symm

theorem poisson_below_limit (input : countingInput broad (1/3)) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ j in atTop, a j≤b j) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun j => log (a j)/log (b j)) atTop (𝓝 β)) (m : ℕ) :
    Tendsto (fun j => below (forecastBand (a j) (b j)) m) atTop (𝓝 (poissonBelow β m)) := by
  simp only [below_sum,poissonBelow]
  exact tendsto_finsetSum _ (fun h _ => poisson_level_limit input ha hb order hp h1 ratio h)

theorem poisson_level_pos {β : ℝ} (hp : 0<β) (h1 : β<1) (h : ℕ) : 0<poissonLevel β h := by
  have pos : 0 < intensity β := mul_pos (by norm_num) (neg_pos.mpr (log_neg hp h1))
  exact mul_pos (rpow_pos_of_pos hp _) (div_pos (pow_pos pos _) (by positivity))

#print axioms poisson_level_limit
#print axioms poisson_below_limit
#print axioms poisson_level_pos
end
end Erdos478.CollisionPatterns
