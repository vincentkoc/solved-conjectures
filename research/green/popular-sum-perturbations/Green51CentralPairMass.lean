import Mathlib

/-! # A lower bound for the number of witnesses from two central Hamming layers -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset

theorem choose_floor {m a : ℕ} (le : a ≤ m) :
    2 ^ (2 * min a (m - a)) ≤ (m + 1) * m.choose a := by
  let k := min a (m - a)
  have room : 2 * k ≤ m := by dsimp [k]; omega
  have middle : (2 * k).choose k ≤ m.choose a := by
    have first := Nat.choose_le_choose k room
    by_cases low : a ≤ m - a
    · simpa [k,min_eq_left low] using first
    · have eq : k = m - a := min_eq_right (by omega)
      rw [eq,Nat.choose_symm le] at first
      rwa [eq]
  calc
    2 ^ (2 * k) = ∑ i ∈ range (2 * k + 1), (2 * k).choose i := (Nat.sum_range_choose _).symm
    _ ≤ ∑ _i ∈ range (2 * k + 1), (2 * k).choose k := by
      apply sum_le_sum
      intro i _
      exact Nat.choose_le_centralBinom i k
    _ = (2 * k + 1) * (2 * k).choose k := by simp
    _ ≤ _ := Nat.mul_le_mul (by omega) middle

theorem central_product {n a b c w : ℕ} (room : a + b + c ≤ n)
    (loI : n ≤ 2 * (a + c) + w) (hiI : 2 * (a + c) ≤ n + w)
    (loJ : n ≤ 2 * (b + c) + w) (hiJ : 2 * (b + c) ≤ n + w) :
    2 ^ (n - w) ≤ (n + 1)^2 * ((a + b).choose a * (n - (a + b)).choose c) := by
  let d := a + b
  have ad : a ≤ d := by dsimp [d]; omega
  have cd : c ≤ n - d := by dsimp [d]; omega
  have one := choose_floor ad
  have two := choose_floor cd
  have h : n - w ≤ 2 * min a (d - a) + 2 * min c (n - d - c) := by dsimp [d]; omega
  calc
    2 ^ (n - w) ≤ 2 ^ (2 * min a (d - a) + 2 * min c (n - d - c)) := Nat.pow_le_pow_right (by decide) h
    _ = 2 ^ (2 * min a (d - a)) * 2 ^ (2 * min c (n - d - c)) := pow_add _ _ _
    _ ≤ ((d + 1) * d.choose a) * ((n - d + 1) * (n - d).choose c) := Nat.mul_le_mul one two
    _ = ((d + 1) * (n - d + 1)) * (d.choose a * (n - d).choose c) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      rw [sq]
      exact Nat.mul_le_mul (by dsimp [d]; omega) (by omega))

end Green51PopularLayers

#print axioms Green51PopularLayers.choose_floor
#print axioms Green51PopularLayers.central_product
