import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A logarithmic bound for the probability of avoiding a tile -/

open scoped Pointwise

namespace Green51PoissonRows
open Real

theorem log_quadratic {z : ℝ} (lo : 1/2 ≤ z) (hi : z≤1) :
    |Real.log z + (1-z)| ≤ 2*(1-z)^2 := by
  have pos : 0<z := by linarith
  have up := Real.log_le_sub_one_of_pos pos
  have down := Real.one_sub_inv_le_log_of_pos pos
  have ident : z⁻¹-1-(1-z)=(1-z)^2/z := by field_simp <;> ring
  have small : (1-z)^2/z ≤ 2*(1-z)^2 := by
    apply (div_le_iff₀ pos).mpr
    nlinarith [mul_nonneg (sq_nonneg (1-z)) (by linarith : 0≤2*z-1)]
  exact abs_le.mpr ⟨by linarith,by nlinarith [sq_nonneg (1-z)]⟩

theorem log_tile {p z e C D : ℝ} (lo : 0≤p) (hi : p≤1) (cp : 0≤C) (z₁ : z≤1)
    (cap : e+C≤D) (small : D*p^2≤1/2) (err : |(1-z)-e*p^2|≤C*p^3) :
    1/2≤z ∧ |Real.log z+e*p^2|≤(C+2*D^2)*p^3 := by
  have p₃ : p^3≤p^2 := by nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hi)]
  have p₄ : p^4≤p^3 := by nlinarith [mul_nonneg (pow_nonneg lo 3) (sub_nonneg.mpr hi)]
  have loss : 1-z≤D*p^2 := by
    have up := (abs_le.mp err).2
    nlinarith [mul_le_mul_of_nonneg_left p₃ cp,mul_le_mul_of_nonneg_right cap (sq_nonneg p)]
  have z₀ : 1/2≤z := by linarith
  have sq : (1-z)^2 ≤ (D*p^2)^2 := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr z₁) loss 2
  refine ⟨z₀,?_⟩
  have h := log_quadratic z₀ z₁
  have delta : |e*p^2-(1-z)|≤C*p^3 := by rwa [abs_sub_comm]
  calc
    _ = |(Real.log z+(1-z))+(e*p^2-(1-z))| := by congr 1; ring
    _ ≤ |Real.log z+(1-z)|+|e*p^2-(1-z)| := abs_add_le ..
    _ ≤ 2*(1-z)^2+C*p^3 := add_le_add h delta
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p₄ (sq_nonneg D)]

end Green51PoissonRows

#print axioms Green51PoissonRows.log_quadratic
#print axioms Green51PoissonRows.log_tile
