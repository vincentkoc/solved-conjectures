import Green51JointTraceEvaluation

/-! # Uniform trace words from the unrestricted shear coordinate -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def horizontalMap {r : ℕ} (s : Fin r → K) : K →ₗ[F] Module.Dual F (Fin r → F) :=
  (Fintype.linearCombination F s).dualMap.comp
    ((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).toLinearMap

theorem horizontal_rank {r : ℕ} (s : Fin r → K) :
    Module.finrank F (horizontalMap s).range=tupleRank s := by
  rw [horizontalMap,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range,Fintype.range_linearCombination]
  rfl

theorem horizontal_iff {r : ℕ} (s : Fin r → K) (b : K) (v : Fin r → F) :
    horizontalMap s b=Fintype.linearCombination F v ↔ ∀ i,Algebra.trace F K (b*s i)=v i := by
  have ev (i : Fin r) : horizontalMap s b (Pi.single i 1)=Algebra.trace F K (b*s i) := by
    change Algebra.trace F K (b*(Fintype.linearCombination F s (Pi.single i 1)))=_
    rw [single_combination]
  constructor
  · intro h i
    rw [←ev,h,single_combination]
  · intro h
    apply (Pi.basisFun F (Fin r)).ext
    intro i
    rw [Pi.basisFun_apply,ev,single_combination,h]

theorem horizontal_count {r : ℕ} (s : Fin r → K) (rk : tupleRank s=r) (v : Fin r → F) :
    (univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)=v i)).card*2^r=Fintype.card K := by
  classical
  have onto : Function.Surjective (horizontalMap s) := by
    rw [←LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    simp [horizontal_rank,rk,Subspace.dual_finrank_eq]
  obtain ⟨b0,h0⟩ := onto (Fintype.linearCombination F v)
  have eqv : univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)=v i) =
      linearFibre (horizontalMap s) (horizontalMap s b0) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,linear_fibre_mem,h0,horizontal_iff]
  rw [eqv]
  simpa only [horizontal_rank,rk] using attained_fibre (horizontalMap s) b0

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.horizontalMap
#print axioms Green51LabelledCoverPaths.horizontal_rank
#print axioms Green51LabelledCoverPaths.horizontal_iff
#print axioms Green51LabelledCoverPaths.horizontal_count
