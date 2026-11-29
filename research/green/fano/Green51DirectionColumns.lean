import Green51DirectionRelations

/-! # Parity checks of a binary direction set -/

namespace Green51DirectionColumns
open Finset Green53ParityThreshold
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] {ι : Type*} [Fintype ι]

noncomputable abbrev matrix (v : ι → G) := Fintype.linearCombination F v
noncomputable def col (v : ι → G) (i : ι) : Module.Dual F (matrix v).ker :=
  (LinearMap.proj i).comp (matrix v).ker.subtype

theorem indicator_mem (v : ι → G) (T : Finset ι) (rel : (∑ i ∈ T, v i)=0) :
    (fun i => if i ∈ T then (1:F) else 0) ∈ (matrix v).ker := by
  classical
  change (∑ i : ι, (if i ∈ T then (1:F) else 0) • v i)=0
  simpa [ite_smul,←sum_filter] using rel

theorem cut (v : ι → G) (S : Finset ι) (h : (∑ i ∈ S, col v i)=0) :
    ∃ l : G →ₗ[F] F, ∀ i, l (v i) = (if i ∈ S then 1 else 0) := by
  classical
  apply (Green51DirectionRelations.extend_iff v (fun i => if i ∈ S then (1:F) else 0)).2
  intro T rel
  let x : ι → F := fun i => if i ∈ T then 1 else 0
  have zero : x ∈ (matrix v).ker := indicator_mem v T rel
  have eq := LinearMap.congr_fun h (⟨x,zero⟩ : (matrix v).ker)
  simp only [LinearMap.sum_apply,col,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,LinearMap.zero_apply] at eq
  change (∑ i ∈ S, if i∈T then (1:F) else 0)=0 at eq
  rw [←sum_filter] at eq ⊢
  have same : T.filter (fun i => i ∈ S) = S.filter (fun i => i ∈ T) := by ext; simp [and_comm]
  rwa [same]
end Green51DirectionColumns

#print axioms Green51DirectionColumns.matrix
#print axioms Green51DirectionColumns.col
#print axioms Green51DirectionColumns.indicator_mem
#print axioms Green51DirectionColumns.cut
