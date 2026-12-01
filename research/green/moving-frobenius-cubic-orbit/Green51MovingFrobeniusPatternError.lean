import Green51MovingFrobeniusSignals
import Green51PowerOrbitCellComparison

/-! # the original word frequencies for arbitrary Frobenius exponents -/

open scoped Pointwise

open Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs Green51QuarticGraphs

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem finite_error (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F) :
    |frequency (fun i => polynomial (u i) (b i) (z i) (e+2)) w-
      mass (joint id (reciprocalMap u b) (rightMap u 0 0)) (w-parityVector K I)| ≤
    1/((Fintype.card K:ℝ)-1)+penalty (Fintype.card K) ((degree e).gcd (Fintype.card K-1)) := by
  classical
  let V := I → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have h := frequency_error u z (shears b (e+2)) nu w
  simp_rw [polynomial_eq,signal_eq] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (cells (reciprocalMap u b) (rightMap u 0 0) (degree_pos e) _))

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.finite_error
