import Green51UniformDilationCoordinates
import Green51PolynomialObservationCells

/-! # uniform comparison with the image of two unconstrained field coordinates -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {K V : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] [AddCommGroup V] [Module F V]
    [Fintype V] [Fintype (Module.Dual F V)]

theorem cells (A B : K →ₗ[F] V) {j : ℕ} (hj : 0 < j) (w : V) :
    |mass (joint (·^j) A B) w-mass (joint id A B) w| ≤ penalty (Fintype.card K) (j.gcd (Fintype.card K-1)) := by
  classical
  let δ := penalty (Fintype.card K) (j.gcd (Fintype.card K-1))
  rw [cell_projection,cell_projection,←sub_div,←sum_sub_distrib,abs_div]
  have count : 0 < (Fintype.card (Module.Dual F V):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [abs_of_pos count,div_le_iff₀ count]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _l : Module.Dual F V,δ := by
         apply sum_le_sum
         intro l _
         rw [←mul_sub,abs_mul,Green51ReciprocalCubes.sign_abs,one_mul]
         exact mode_comparison A B l hj
       _ = _ := by simp [δ,mul_comm]

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.cells
