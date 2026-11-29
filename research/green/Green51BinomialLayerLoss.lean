import Mathlib

/-! # A finite loss bound for a central binomial layer -/

open Finset
open scoped Classical Pointwise Topology
namespace Green51MiddleMass

/-- A layer between two antipodal equal-radius balls loses at most a quadratic fraction
of the central binomial coefficient. -/
theorem layer_loss {m r d i : ℕ} (shape : m = 2 * r + d + 1) (low : r ≤ i) (high : i ≤ m - r) :
    (m:ℝ) * m.choose (m/2) ≤ m * m.choose i + 2 * (d + 1:ℝ)^2 * m.choose (m/2) := by
  let k := m/2
  let C (j : ℕ) : ℝ := m.choose j
  have Cpos (j) : 0 ≤ C j := by dsimp [C]; positivity
  have step (j : ℕ) (lo : r ≤ j) (hi : j < k) :
      (m:ℝ) * C (j + 1) ≤ m * C j + 2 * (d + 1:ℝ) * C k := by
    have jm : j ≤ m := by dsimp [k] at hi; omega
    have raise : C j ≤ C (j + 1) := by
      dsimp [C]; exact_mod_cast Nat.choose_le_succ_of_lt_half_left hi
    have ck : C (j + 1) ≤ C k := by
      dsimp [C, k]; exact_mod_cast Nat.choose_le_middle (j + 1) m
    have id : C (j + 1) * ((j:ℝ) + 1) = C j * ((m:ℝ) - j) := by
      dsimp [C]
      simpa only [←Nat.cast_sub jm, ←Nat.cast_one (R:=ℝ), ←Nat.cast_add, ←Nat.cast_mul] using
        congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq m j)
    have half : 2 * (j:ℝ) ≤ m := by
      exact_mod_cast (show 2 * j ≤ m by dsimp [k] at hi; omega)
    have dist : (m:ℝ) - 2 * j - 1 ≤ d + 1 := by
      have mval : (m:ℝ) = 2 * r + d + 1 := by exact_mod_cast shape
      have start : (r:ℝ) ≤ j := by exact_mod_cast lo
      linarith
    have gain : (m:ℝ) * (C (j + 1) - C j) ≤ 2 * (d + 1:ℝ) * C k := calc
      _ ≤ 2 * ((m:ℝ) - j) * (C (j + 1) - C j) := by gcongr; linarith
      _ = 2 * ((m:ℝ) - 2 * j - 1) * C (j + 1) := by linarith only [id]
      _ ≤ 2 * (d + 1:ℝ) * C (j + 1) := by gcongr
      _ ≤ _ := by gcongr
    linarith only [gain]
  have grow (a b : ℕ) (lo : r ≤ a) (ab : a ≤ b) (top : b ≤ k) :
      (m:ℝ) * C b ≤ m * C a + ((b:ℝ) - a) * (2 * (d + 1:ℝ) * C k) := by
    induction ab with
    | refl => simp
    | @step b below ih =>
      have prev := ih (by omega)
      have walk := step b (lo.trans below) (Nat.lt_of_succ_le top)
      push_cast
      linarith only [prev, walk]
  let a := min i (m - i)
  have af : a ≤ k := by dsimp [a, k]; omega
  have ar : r ≤ a := by dsimp [a]; omega
  have gap : k ≤ a + (d + 1) := by dsimp [a, k]; omega
  have symm : C a = C i := by
    rcases le_total i (m - i) with h|h
    · simp [a, h]
    · dsimp [a, C]; rw [min_eq_right h, Nat.choose_symm (by omega)]
  have lim := grow a k ar af le_rfl
  rw [symm] at lim
  have kg : (k:ℝ) - a ≤ d + 1 := by
    have h : (k:ℝ) ≤ a + (d + 1:ℝ) := by exact_mod_cast gap
    linarith only [h]
  have c := mul_le_mul_of_nonneg_right kg (by positivity : 0 ≤ 2 * (d + 1:ℝ) * C k)
  change (m:ℝ) * C k ≤ m * C i + 2 * (d + 1:ℝ)^2 * C k
  linarith only [lim, c]

end Green51MiddleMass

#print axioms Green51MiddleMass.layer_loss
