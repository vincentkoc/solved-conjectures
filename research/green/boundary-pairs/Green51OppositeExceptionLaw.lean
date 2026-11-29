import Green51OppositeFamilyLower

/-! # Almost every exceptional row has a sumset one deletion away -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Filter Green51ProfileLaws Green51HyperplaneAsymptotic Green51HyperplaneRoots Green51HyperplaneForms
open scoped Classical Pointwise Topology

theorem almost_every_row :
    Tendsto (fun n => ((goodRows (Half n)).card:ℝ)/(leading (scale n):ℝ)) atTop (𝓝 1) := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  have lo : Tendsto (fun n => 1-gapBudget (scale n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (budget_limit.comp grow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds (fun n => good_lower _ (half_size n)) _
  intro n
  have g : (goodRows (Half n)).card ≤ (badPatterns (Half n)).card := card_le_card (filter_subset ..)
  have high := (totals _ (half_size n)).1
  rw [pattern_card] at high
  have bound : (goodRows (Half n)).card ≤ leading (scale n) := g.trans high
  have boundR : ((goodRows (Half n)).card : ℝ) ≤ ((leading (scale n)) : ℝ) := Nat.cast_le.mpr bound
  exact div_le_one_of_le₀ boundR (Nat.cast_nonneg _)

theorem opposite_families (η : ℝ) (nonneg : 0≤η) (bound : η<1) :
    ∀ᶠ n : ℕ in atTop, η*(exceptionalSets n : ℝ) < (outside (F × Half n)).card := by
  filter_upwards [outside_lower η bound] with n lower
  have formula := (expansion n).2.2
  have upper : exceptionalSets n ≤ (16*scale n-1)*fixed n := (Nat.le_add_right _ _).trans_eq formula
  have high := (totals _ (half_size n)).1
  have s : exceptionalSets n ≤ (16*scale n-1)*leading (scale n) := upper.trans (Nat.mul_le_mul_left _ high)
  have sr : (exceptionalSets n:ℝ) ≤ (16*scale n-1:ℕ)*(leading (scale n):ℝ) := by exact_mod_cast s
  rw [mul_assoc] at lower
  exact (mul_le_mul_of_nonneg_left sr nonneg).trans_lt lower

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.almost_every_row
#print axioms Green51BoundaryPairs.opposite_families
