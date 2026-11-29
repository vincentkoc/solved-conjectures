import Green51CriticalMissingMoments
import Green51PointMassBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Exponential partial sums for a prescribed number of missing directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset Filter Real
open scoped Topology

noncomputable def poissonPartial (rate : ℝ) (b s : ℕ) : ℝ :=
  rate^b/b.factorial * ∑ j∈range (s+1),(-rate)^j/j.factorial

theorem coefficient_product (rate : ℝ) (b j : ℕ) :
    sieveTerm b j*(rate^(b+j)/(b+j).factorial) =
      (rate^b/b.factorial)*((-rate)^j/j.factorial) := by
  have F := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b j)
  rw [Nat.add_sub_cancel_left] at F
  have eq : ((b+j).choose b:ℝ)*b.factorial*j.factorial=(b+j).factorial := by exact_mod_cast F
  have bp : (0:ℝ)<b.factorial := by exact_mod_cast Nat.factorial_pos b
  have jp : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have sp : (0:ℝ)<(b+j).factorial := by exact_mod_cast Nat.factorial_pos (b+j)
  dsimp [sieveTerm]
  rw [show -rate=(-1)*rate by ring,mul_pow,pow_add]
  field_simp
  rw [←eq]
  ring

theorem poisson_series_limit (rate : ℝ) (b : ℕ) :
    Tendsto (fun s => poissonPartial rate b s) atTop (𝓝 (rate^b/b.factorial*Real.exp (-rate))) := by
  have lim := (NormedSpace.expSeries_div_hasSum_exp (-rate)).tendsto_sum_nat
  rw [←Real.exp_eq_exp_ℝ] at lim
  exact (lim.comp (tendsto_add_atTop_nat 1)).const_mul _

theorem partial_critical_limit (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t))
    (b s : ℕ) :
    Tendsto (fun n => partialMoment (Green51HyperplaneAsymptotic.Half n) b s (p n))
      atTop (𝓝 (poissonPartial (Real.exp (-t)) b s)) := by
  unfold partialMoment poissonPartial
  rw [mul_sum]
  simp_rw [←coefficient_product]
  exact tendsto_finsetSum _ fun j _ => (critical_factorial p positive center (b+j)).const_mul _

end Green51PoissonRows

#print axioms Green51PoissonRows.poissonPartial
#print axioms Green51PoissonRows.coefficient_product
#print axioms Green51PoissonRows.poisson_series_limit
#print axioms Green51PoissonRows.partial_critical_limit
