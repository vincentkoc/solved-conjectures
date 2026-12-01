import Green95CarryPathBudgets
import Green95CarryPathSpectrum

/-! Explicit exponential upper and lower estimates for the optimal triangle path. -/

open Finset Real Green95CarryPathBudgets Green95CarryPathSpectrum

namespace Green95CarryPathGrowth

theorem weighted_lower {g i : ℕ} (n : ℕ) (hi : i < g) :
    rate g ^ n * weight g i ≤ (envelope g n i : ℝ) := by
  induction n generalizing i with
  | zero => simpa [envelope, weight] using cos_le_one ((2*(i:ℝ)+1)*angle g)
  | succ n ih =>
    simp only [pow_succ, mul_assoc, ← eigenvalue hi.le, Finset.mul_sum, envelope, lowStep,
      Nat.cast_sum]
    exact sum_le_sum (fun j hj => ih (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le ..)))

theorem weighted_upper {g i : ℕ} (n : ℕ) (hi : i < g) :
    (envelope g n i : ℝ) * weight g (g-1) ≤ rate g ^ n * weight g i := by
  induction n generalizing i with
  | zero =>
    simpa [envelope] using weight_antitone (show i ≤ g-1 by omega) (show g-1 < g by omega)
  | succ n ih =>
    simp only [pow_succ, mul_assoc, ← eigenvalue hi.le, Finset.mul_sum, envelope, lowStep,
      Nat.cast_sum, Finset.sum_mul]
    exact sum_le_sum (fun j hj => ih (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le ..)))

def total (g edges : ℕ) : ℕ := ∑ i ∈ range g, envelope g edges i

theorem total_lower {g : ℕ} (hg : 0 < g) (n : ℕ) :
    rate g ^ n * weight g 0 ≤ total g n := by
  refine (weighted_lower n hg).trans ?_
  exact_mod_cast (single_le_sum (f := envelope g n) (fun j _ => Nat.zero_le _) (mem_range.mpr hg))

theorem total_upper (g : ℕ) (n : ℕ) :
    (total g n : ℝ) * weight g (g-1) ≤ (g : ℝ) * rate g ^ n := by
  unfold total
  rw [Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ i ∈ range g, rate g ^ n * weight g i :=
      sum_le_sum (fun i hi => weighted_upper n (mem_range.mp hi))
    _ ≤ ∑ _i ∈ range g, rate g ^ n := sum_le_sum (fun i _ => by
      have h := cos_le_one ((2*(i:ℝ)+1)*angle g)
      simpa [weight] using mul_le_mul_of_nonneg_left h (pow_nonneg (rate_pos g).le n))
    _ = _ := by simp

end Green95CarryPathGrowth
