import Erdos478SparseCoefficientBounds

/-! # Fixed weight levels in a triangular array of rare answers -/

namespace Erdos478.SparseBand
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

theorem coefficient_limit (u : α → ℝ) (s : ℕ → Finset α) (b : ℕ → ℝ) {μ : ℝ}
    (bounds : ∀ᶠ j in atTop, ∀ i∈s j, 0≤u i ∧ u i≤b j)
    (mass : Tendsto (fun j => ∑ i∈s j,u i) atTop (𝓝 μ)) (small : Tendsto b atTop (𝓝 0)) (h : ℕ) :
    Tendsto (fun j => coeff u (s j) h) atTop (𝓝 (μ^h/(h.factorial:ℝ))) := by
  induction h with
  | zero => simp
  | succ h ih =>
    let c : ℝ := h+1
    have pos : 0<c := by dsimp [c]; positivity
    have scaled := (mass.sub (small.const_mul (h:ℝ))).mul ih
    have lo := scaled.div_const c
    have hi := (mass.mul ih).div_const c
    simp only [mul_zero,sub_zero] at lo
    have limitEq : μ*(μ^h/(h.factorial:ℝ))/c = μ^(h+1)/((h+1).factorial:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ']
      dsimp [c]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [← limitEq]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [bounds] with j hj
      exact (div_le_iff₀ pos).mpr (by simpa only [c,mul_comm] using (coeff_step u (s j) hj h).1)
    · filter_upwards [bounds] with j hj
      exact (le_div_iff₀ pos).mpr (by simpa only [c,mul_comm] using (coeff_step u (s j) hj h).2)

#print axioms coefficient_limit
end
end Erdos478.SparseBand
