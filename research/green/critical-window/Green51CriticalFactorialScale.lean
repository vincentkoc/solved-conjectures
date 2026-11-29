import Green51AvailableDirectionsLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The critical factorial-moment scale for binary subsets -/

open scoped Pointwise

namespace Green51PoissonRows
open Filter Real
open scoped Topology

theorem tilted_count (h j : ℕ) (pos : 0<h) (p err : ℝ) :
    (((h-1).choose j:ℕ):ℝ)*Real.exp (-(j:ℝ)*h*p^2/2+err) =
    ((((h-1).choose j:ℕ):ℝ)/(h:ℝ)^j)*((h:ℝ)*Real.exp (-(h:ℝ)*p^2/2))^j*Real.exp err := by
  have eq : -(j:ℝ)*h*p^2/2=(j:ℝ)*(-(h:ℝ)*p^2/2) := by ring
  rw [eq,Real.exp_add,Real.exp_nat_mul,mul_pow]
  have hp : 0<(h:ℝ) := by exact_mod_cast pos
  field_simp

theorem tilted_limit (h : ℕ → ℕ) (grow : Tendsto h atTop atTop)
    (j : ℕ) (p e : ℕ → ℝ) {rate : ℝ}
    (mean : Tendsto (fun n => (h n:ℝ)*Real.exp (-(h n:ℝ)*(p n)^2/2)) atTop (𝓝 rate))
    (error : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ((((h n)-1).choose j:ℕ):ℝ)*Real.exp (-(j:ℝ)*(h n:ℝ)*(p n)^2/2+e n))
      atTop (𝓝 (rate^j/j.factorial)) := by
  have ratio := (available_directions_ratio j).comp grow
  have lim := (ratio.mul (mean.pow j)).mul (Real.continuous_exp.continuousAt.tendsto.comp error)
  have val : 1/(j.factorial:ℝ)*rate^j*Real.exp 0=rate^j/j.factorial := by rw [Real.exp_zero]; ring
  rw [val] at lim
  apply lim.congr'
  filter_upwards [grow.eventually_ge_atTop 1] with n hn
  exact (tilted_count (h n) j (by omega) (p n) (e n)).symm

end Green51PoissonRows

#print axioms Green51PoissonRows.tilted_count
#print axioms Green51PoissonRows.tilted_limit
