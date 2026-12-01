import Mathlib

/-! A denominator gap for partial sums of positive reciprocal products. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

open scoped BigOperators

theorem denominator_gap {α : Type*} (s : Finset α) (v : α → ℕ) {Q : ℕ}
    (hQ : 0 < Q) (hv : ∀ i ∈ s, v i ∣ Q)
    (hs : ∑ i ∈ s, (1 : ℚ) / v i < 1) :
    1 ≤ (Q : ℚ) * (1 - ∑ i ∈ s, (1 : ℚ) / v i) := by
  have hsum : (Q : ℚ) * (∑ i ∈ s, (1 : ℚ) / v i) =
      (↑(∑ i ∈ s, Q / v i) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_div (hv i hi) (by
      have hpos := Nat.pos_of_dvd_of_pos (hv i hi) hQ
      exact_mod_cast hpos.ne')]
    ring
  have hlt : (↑(∑ i ∈ s, Q / v i) : ℚ) < Q := by
    rw [← hsum]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left hs (by exact_mod_cast hQ : (0 : ℚ) < Q))
  have hnat : (∑ i ∈ s, Q / v i) + 1 ≤ Q := by exact_mod_cast hlt
  have hcast : (↑(∑ i ∈ s, Q / v i) : ℚ) + 1 ≤ Q := by exact_mod_cast hnat
  rw [mul_sub, mul_one, hsum]
  linarith

#print axioms Arxiv.«1207.5099».CycleHeight.denominator_gap

end Arxiv.«1207.5099».CycleHeight
