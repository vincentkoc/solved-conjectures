import Green51NecessaryShearRank
import Green51SurvivingLabelEnumeration

/-! # A two-fibre upper bound on correction patterns in an observed cubic sample -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima Green51RandomCubicWindow
open Green51AdaptiveShearRepair Green51LabelledOmissions Green51LabelledCoverPaths
open Green51EvenRelationCovers
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def historyMap {n : ℕ} (u : Fin n → K×K) : (K×K) →ₗ[F] (Fin n → F) :=
  LinearMap.pi (fun i => traceDual K (u i))

theorem history_apply {n : ℕ} (u : Fin n → K×K) (p : K×K) (i : Fin n) :
    historyMap u p i=Algebra.trace F K ((u i).1*p.1+(u i).2*p.2) := trace_dual_apply _ _

theorem omitted_capacity {n : ℕ} (D : Finset (K×K)) (w : F) (u : Fin n → K×K)
    (ind : LinearIndependent F (fun j : omitted D w u => j.val.1)) :
    2^(omitted D w u).card ≤ (pairedFibres (historyMap u) (fun _ => w)).card := by
  let S := omitted D w u
  have points : LinearIndependent F (fun j : S => j.val) :=
    LinearIndependent.of_comp (LinearMap.fst F K K) ind
  have list : LinearIndependent F (listing S) :=
    points.comp (labelEquiv S) (labelEquiv S).injective
  apply paired_fibre_capacity _ _ _ list
  intro j
  funext i
  exact (history_apply u _ i).trans (((omitted_mem _ _ _ _).mp (labelEquiv S j).property).2 i)

theorem physical_capacity {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) (shatter : shatters m e z v) :
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K (2^(e+m)-3)) w v
    2^S.card ≤ (pairedFibres (historyMap (embedUnits n (sampleCoordinates v))) (fun _ => w)).card :=
  omitted_capacity _ _ _ (necessary_rank hm dim z e v shatter)

end Green51RepairCapacity

#print axioms Green51RepairCapacity.historyMap
#print axioms Green51RepairCapacity.history_apply
#print axioms Green51RepairCapacity.omitted_capacity
#print axioms Green51RepairCapacity.physical_capacity
