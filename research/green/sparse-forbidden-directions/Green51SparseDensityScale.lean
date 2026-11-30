import Green51FractionalGirthLayer
import Green51ForbiddenDirectionCount

/-! # Power-size obstruction estimates on all large dimensions -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51Hyperplane Green51HigherCircuitCovers
open scoped Classical Topology
namespace Green51SparseDirections

theorem density_band (k : ℕ) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2) :
    ∃ h : ℕ, k ≤ h ∧ 0 < h ∧ ∀ᶠ n : ℕ in atTop,∃ s : ℕ,
      threshold (2 * s) < 1 / 2 - c / √(n : ℝ) ∧
      (h + 1) * (n + 1 + n / (h + 1)) ≤ (2 * h + 1) * (2 * s + 3) := by
  let y := 2 * π * c ^ 2
  have gap : 0 < 2 - y := sub_pos.mpr upper
  obtain ⟨j,hj⟩ := exists_nat_gt (3 / (2 - y))
  let h := j + k + 1
  have grow := (div_lt_iff₀ gap).mp hj
  have hjh : (j : ℝ) ≤ (h : ℝ) + 2 := by dsimp [h];push_cast;linarith
  have big := mul_le_mul_of_nonneg_right hjh gap.le
  have scale : y < ((2 * h + 1 : ℕ) : ℝ) / ((h + 2 : ℕ) : ℝ) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    push_cast
    nlinarith only [grow,big]
  refine ⟨h,by dsimp [h];omega,by dsimp [h];omega,?_⟩
  filter_upwards [density_layer (h + 2) (h + 1) (2 * h + 1) (by omega) (by omega) hc scale] with n h'
  obtain ⟨s,rank,dense⟩ := h'
  have rem := Nat.div_mul_le_self n (h + 1)
  refine ⟨s,dense,?_⟩
  nlinarith only [rank,rem]

theorem amplify (n k h d : ℕ) (large : (2 * k) * (h + 1) ≤ n)
    (low : (n / (h + 1) + 1 - k) ^ k ≤ d * h ^ k) :
    n ^ k ≤ d * (2 * (h + 1) * h) ^ k := by
  let r := n / (h + 1)
  have rk : 2 * k ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr large
  have back : (r + 1 - k) + k = r + 1 := Nat.sub_add_cancel (by omega)
  have twice : r + 1 ≤ 2 * (r + 1 - k) := by omega
  have more : n < (h + 1) * (r + 1) := Nat.lt_mul_div_succ n (by omega)
  have source : n ≤ (2 * (h + 1)) * (r + 1 - k) := by
    have := Nat.mul_le_mul_left (h + 1) twice
    nlinarith only [more,this]
  calc n ^ k ≤ ((2 * (h + 1)) * (r + 1 - k)) ^ k := Nat.pow_le_pow_left source _
       _ = (2 * (h + 1)) ^ k * (r + 1 - k) ^ k := mul_pow _ _ _
       _ ≤ (2 * (h + 1)) ^ k * (d * h ^ k) := Nat.mul_le_mul_left _ low
       _ = _ := by rw [mul_pow (2 * (h + 1)) h];ring

end Green51SparseDirections

#print axioms Green51SparseDirections.density_band
#print axioms Green51SparseDirections.amplify
