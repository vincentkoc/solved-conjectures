import Green51BinaryRankFibreMass
import Green51RandomCubicCoverageWindow

/-! # The rank of simultaneous trace constraints on uniformly sampled rows -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def traceDual (K : Type*) [Field K] [Fintype K] [CharP K 2] [Algebra F K] :
    (K×K) ≃ₗ[F] Module.Dual F (K×K) :=
  let e := (Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)
  (e.prodCongr e).trans (Module.dualProdDualEquivDual F K K)

theorem trace_dual_apply (u v : K×K) :
    traceDual K u v=Algebra.trace F K (u.1*v.1+u.2*v.2) := by
  change Algebra.trace F K (u.1*v.1)+Algebra.trace F K (u.2*v.2)=_
  rw [map_add]

noncomputable def sampleEvaluation {r : ℕ} (x : Fin r → K×K) :
    (K×K) →ₗ[F] Module.Dual F (Fin r → F) :=
  (Fintype.linearCombination F x).dualMap.comp (traceDual K).toLinearMap

theorem evaluation_rank {r : ℕ} (x : Fin r → K×K) :
    Module.finrank F (sampleEvaluation x).range=tupleRank x := by
  rw [sampleEvaluation,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range,Fintype.range_linearCombination]
  rfl

theorem single_combination {V : Type*} [AddCommGroup V] [Module F V]
    {r : ℕ} (v : Fin r → V) (i : Fin r) :
    Fintype.linearCombination F v (Pi.single i 1)=v i := by
  classical
  simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

theorem evaluation_iff {r : ℕ} (x : Fin r → K×K) (u : K×K) (w : Fin r → F) :
    sampleEvaluation x u=Fintype.linearCombination F w ↔
      ∀ i,Algebra.trace F K (u.1*(x i).1+u.2*(x i).2)=w i := by
  have left (i : Fin r) : sampleEvaluation x u (Pi.single i 1)=
      Algebra.trace F K (u.1*(x i).1+u.2*(x i).2) := by
    change traceDual K u (Fintype.linearCombination F x _)=_
    rw [single_combination,trace_dual_apply]
  constructor
  · intro e i
    rw [←left,e,single_combination]
  · intro h
    apply (Pi.basisFun F (Fin r)).ext
    intro i
    rw [Pi.basisFun_apply,left,single_combination,h]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.traceDual
#print axioms Green51SparseOrbitCounts.trace_dual_apply
#print axioms Green51SparseOrbitCounts.sampleEvaluation
#print axioms Green51SparseOrbitCounts.evaluation_rank
#print axioms Green51SparseOrbitCounts.single_combination
#print axioms Green51SparseOrbitCounts.evaluation_iff
