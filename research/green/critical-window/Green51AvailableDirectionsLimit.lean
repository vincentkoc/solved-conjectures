import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic.FieldSimp

/-! # The fixed-order binomial coefficient for the available nonzero directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Filter Asymptotics
open scoped Topology

theorem available_directions_ratio (j : ℕ) :
    Tendsto (fun h : ℕ => (((h-1).choose j:ℕ):ℝ)/(h:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
  have nz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^j / j.factorial ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    positivity
  have equiv := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose j)
  have step := (tendsto_natCast_div_add_atTop (1:ℝ)).pow j
  have both := (equiv.mul step).div_const (j.factorial:ℝ)
  simp only [one_pow,one_mul] at both
  rw [←tendsto_add_atTop_iff_nat 1]
  apply both.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have fac : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  dsimp
  rw [Nat.cast_add,Nat.cast_one,div_pow]
  field_simp

end Green51PoissonRows

#print axioms Green51PoissonRows.available_directions_ratio
