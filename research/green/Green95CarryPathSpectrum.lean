import Mathlib

/-! The positive eigenvector for the digit transition `i + j < g`. -/

open Finset Real

namespace Green95CarryPathSpectrum

noncomputable def angle (g : ℕ) : ℝ := π / (4 * g + 2)
noncomputable def weight (g i : ℕ) : ℝ := cos ((2 * i + 1) * angle g)
noncomputable def rate (g : ℕ) : ℝ := (2 * sin (angle g))⁻¹

theorem angle_pos (g : ℕ) : 0 < angle g := by
  unfold angle
  positivity

theorem angle_identity (g : ℕ) : (2 * (g : ℝ) + 1) * angle g = π / 2 := by
  unfold angle
  field_simp
  ring

theorem weight_pos {g i : ℕ} (hi : i < g) : 0 < weight g i := by
  apply cos_pos_of_mem_Ioo
  have h := angle_pos g
  constructor
  · have : 0 < (2 * (i : ℝ) + 1) * angle g := by positivity
    linarith [Real.pi_pos]
  · rw [← angle_identity g]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 2*i+1 < 2*g+1 by omega)) h

theorem weight_antitone {g i j : ℕ} (hij : i ≤ j) (hj : j < g) :
    weight g j ≤ weight g i := by
  have ha := angle_pos g
  have bounds (m : ℕ) (hmg : m ≤ g) : (2 * (m : ℝ) + 1) * angle g ∈ Set.Icc 0 π := by
    constructor
    · positivity
    · calc
        _ ≤ (2 * (g : ℝ) + 1) * angle g :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*m+1 ≤ 2*g+1 by omega)) ha.le
        _ ≤ π := by rw [angle_identity]; linarith [pi_pos]
  exact antitoneOn_cos (bounds i (by omega)) (bounds j hj.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)) ha.le)

theorem sine_pos (g : ℕ) : 0 < sin (angle g) := by
  apply sin_pos_of_pos_of_lt_pi (angle_pos g)
  have h : angle g ≤ (2 * (g : ℝ) + 1) * angle g := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (angle_pos g).le]
  rw [angle_identity] at h
  linarith [pi_pos]

theorem rate_pos (g : ℕ) : 0 < rate g := by
  unfold rate
  exact inv_pos.mpr (by linarith [sine_pos g])

theorem sum_cosines (x : ℝ) (m : ℕ) :
    (2 * sin x) * (∑ i ∈ range m, cos ((2 * (i : ℝ) + 1) * x)) = sin (2 * m * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ, Real.two_mul_sin_mul_cos]
    rw [show x - (2 * (m : ℝ) + 1) * x = -(2 * m * x) by ring,
      show x + (2 * (m : ℝ) + 1) * x = 2 * (m + 1) * x by ring, sin_neg]
    ring

theorem eigenvalue {g i : ℕ} (hi : i ≤ g) :
    ∑ j ∈ range (g - i), weight g j = rate g * weight g i := by
  have h := sum_cosines (angle g) (g-i)
  rw [Nat.cast_sub hi, show 2 * ((g : ℝ) - i) * angle g =
      π/2 - (2 * (i : ℝ) + 1) * angle g by linarith [angle_identity g], sin_pi_div_two_sub] at h
  unfold rate weight
  rw [inv_mul_eq_div, eq_div_iff (mul_ne_zero (by norm_num) (sine_pos g).ne'), mul_comm]
  exact h

end Green95CarryPathSpectrum
