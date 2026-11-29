import Green51PointProbabilitySieve
import Green51WeightedDirectionIncidence

/-! # Finite two-sided bounds for each missing-direction point mass -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51BoundaryPairs Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def partialMoment (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] (t s : ℕ) (p : ℝ) : ℝ :=
    ∑ j∈range (s+1),sieveTerm t j * moment V (t+j) p

theorem partial_by_row (t s : ℕ) (p : ℝ) :
    partialMoment V t s p = ∑ B : Finset V, rowWeight p B *
      ∑ j∈range (s+1),sieveTerm t j*((missing B).card.choose (t+j):ℝ) := by
  unfold partialMoment
  simp_rw [moment_by_row,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro j _
  ring

theorem probability_bracket (t s : ℕ) {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    partialMoment V t (2*s+1) p ≤ pointMass V t p ∧
    pointMass V t p ≤ partialMoment V t (2*s) p := by
  rw [partial_by_row,partial_by_row,point_by_row]
  constructor
  · exact sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (row_bracket (missing B).card t s).1 (weight_nonneg lo hi B)
  · exact sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (row_bracket (missing B).card t s).2 (weight_nonneg lo hi B)

end Green51PoissonRows

#print axioms Green51PoissonRows.partialMoment
#print axioms Green51PoissonRows.partial_by_row
#print axioms Green51PoissonRows.probability_bracket
