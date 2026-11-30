import Green51LogarithmicDensityBudget

/-! # Budget selection for a moving density and a dimension cap -/

open scoped Pointwise

open Finset
namespace Green51DensityRadiusBound

theorem budget_under_cap {q α L : ℝ} (pos : 0<q) (less : q<1)
    (ha : 0<α) (small : α≤q^2) (hL : 2≤L) :
    ∃ K : ℕ,0<K ∧ (K:ℝ)≤L ∧ α≤q^K ∧ min (Real.log (1/α)/(2*(-Real.log q))) (L/2) ≤ K := by
  obtain ⟨J,hJ,mass,bound⟩ := logarithmic_budget pos less ha small
  let T := ⌊L⌋₊
  have lo : (T:ℝ)≤L := Nat.floor_le (by linarith)
  have hi : L<(T:ℝ)+1 := Nat.lt_floor_add_one L
  have one : 0<T := by
    by_contra! fail
    have z := Nat.eq_zero_of_le_zero fail
    rw [z,Nat.cast_zero] at hi; linarith
  refine ⟨min J T,lt_min hJ one,?_,?_,?_⟩
  · exact le_trans (by exact_mod_cast min_le_right J T) lo
  · exact mass.trans (pow_le_pow_of_le_one pos.le less.le (min_le_left J T))
  · rw [Nat.cast_min]
    exact min_le_min bound (by linarith)

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.budget_under_cap
