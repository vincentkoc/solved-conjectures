import FormalConjectures.GreensOpenProblems.«66»

/-! The below-endpoint Bambah–Chowla greedy estimate with its leading coefficient. -/

namespace Green66GreedyUpperCoefficient
open Real

theorem greedy {X : ℝ} (positive : 1 ≤ X) :
    ∃ b : ℕ, let a := ⌊sqrt X⌋₊
      ((a^2+b^2:ℕ):ℝ) ≤ X ∧ X-((a^2+b^2:ℕ):ℝ) < 2*sqrt 2*X^(1/4:ℝ) := by
  let a := ⌊sqrt X⌋₊
  let R := X-(a:ℝ)^2
  let b := ⌊sqrt R⌋₊
  have x0 : 0 ≤ X := by linarith
  have sx := sq_sqrt x0
  have aU : (a:ℝ) ≤ sqrt X := Nat.floor_le (sqrt_nonneg _)
  have aL : sqrt X<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have r0 : 0 ≤ R := by
    have ac := pow_le_pow_left₀ (Nat.cast_nonneg _) aU 2
    dsimp [R]; linarith
  have rem : R < 2*sqrt X := by
    have x1 : 1 ≤ sqrt X := by simpa using sqrt_le_sqrt positive
    have sq : (sqrt X-1)^2 ≤ (a:ℝ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    dsimp [R]; nlinarith
  have su := sq_sqrt r0
  have bU : (b:ℝ) ≤ sqrt R := Nat.floor_le (sqrt_nonneg _)
  have bL : sqrt R<(b:ℝ)+1 := Nat.lt_floor_add_one _
  have fits := pow_le_pow_left₀ (Nat.cast_nonneg _) bU 2
  have loss : R-(b:ℝ)^2 ≤ 2*sqrt R := by
    have q := mul_le_mul_of_nonneg_right (show sqrt R-b ≤ 1 by linarith) (show 0 ≤ sqrt R+(b:ℝ) by positivity)
    nlinarith only [q,su,bU]
  have strict := sqrt_lt_sqrt r0 rem
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at strict
  have fourth : sqrt (sqrt X) = X^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul x0]; norm_num
  rw [fourth] at strict
  refine ⟨b,?_⟩
  change ((a^2+b^2:ℕ):ℝ) ≤ X ∧ X-((a^2+b^2:ℕ):ℝ) < _
  push_cast
  dsimp [R] at su loss
  constructor <;> linarith

#print axioms Green66GreedyUpperCoefficient.greedy
end Green66GreedyUpperCoefficient
