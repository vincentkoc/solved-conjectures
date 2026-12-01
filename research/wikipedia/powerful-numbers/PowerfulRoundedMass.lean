import PowerfulSquarefreeDiscrepancy

/-! Mass of a set of marks under a summable weight and its rounded empirical counts. -/

set_option pp.fullNames true
open Finset

namespace PowerfulNumbersDensity.SquarefreeLaw

noncomputable def mass (w : ℕ → ℝ) (E : Set ℕ) : ℝ := ∑' b, E.indicator w b

noncomputable def rounded (s : ℝ) (w : ℕ → ℝ) (b : ℕ) : ℝ := ⌊s * w b⌋₊

theorem rounded_summable {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    {s : ℝ} (hs : 0 ≤ s) : Summable (rounded s w) := by
  apply Summable.of_nonneg_of_le (fun b => Nat.cast_nonneg _)
    (fun b => Nat.floor_le (mul_nonneg hs (h0 b))) (hw.mul_left s)

theorem mass_nonneg {w : ℕ → ℝ} (h0 : ∀ b, 0 ≤ w b) (E : Set ℕ) :
    0 ≤ mass w E := tsum_nonneg (fun b => Set.indicator_nonneg (fun i _ => h0 i) b)

theorem mass_complement {w : ℕ → ℝ} (hw : Summable w) (E : Set ℕ) :
    mass w E + mass w Eᶜ = ∑' b, w b := by
  classical
  unfold mass
  rw [← (hw.indicator E).tsum_add (hw.indicator Eᶜ)]
  apply tsum_congr
  intro b
  by_cases hb : b ∈ E <;> simp [hb]

theorem mass_rounded_le {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    {s : ℝ} (hs : 0 ≤ s) (E : Set ℕ) : mass (rounded s w) E ≤ s * mass w E := by
  classical
  unfold mass
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((rounded_summable hw h0 hs).indicator E)
    ((hw.indicator E).mul_left s)
  intro b
  by_cases hb : b ∈ E
  · simpa [hb, rounded] using Nat.floor_le (R := ℝ) (mul_nonneg hs (h0 b))
  · simp [hb]

theorem mass_initial (w : ℕ → ℝ) (K : ℕ) :
    mass w (↑(range K) : Set ℕ) = ∑ b ∈ range K, w b := by
  classical
  unfold mass
  rw [tsum_eq_sum (s := range K) (fun b hb => Set.indicator_of_notMem hb _)]
  exact sum_congr rfl (fun b hb => Set.indicator_of_mem hb _)

theorem initial_rounding_loss (w : ℕ → ℝ) (s : ℝ) (K : ℕ) :
    s * mass w (↑(range K) : Set ℕ) - mass (rounded s w) (↑(range K) : Set ℕ) ≤ K := by
  rw [mass_initial, mass_initial, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _b ∈ range K, (1:ℝ) := sum_le_sum (fun b _ => by
      have h := Nat.lt_floor_add_one (s*w b)
      change s*w b - (⌊s*w b⌋₊ : ℝ) ≤ 1
      linarith)
    _ = K := by simp

#print axioms PowerfulNumbersDensity.SquarefreeLaw.rounded_summable
#print axioms PowerfulNumbersDensity.SquarefreeLaw.mass_complement
#print axioms PowerfulNumbersDensity.SquarefreeLaw.mass_rounded_le
#print axioms PowerfulNumbersDensity.SquarefreeLaw.initial_rounding_loss

end PowerfulNumbersDensity.SquarefreeLaw
