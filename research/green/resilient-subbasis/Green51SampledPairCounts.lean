import Green51ThinnedDirectionProbability

/-! # Pair counts inside the sampled input -/

open scoped Pointwise

open Finset Green35SidonRounding Green50Downsets Green51PopularLayers Green51SparseExtraction
open scoped Classical Pointwise
namespace Green51SparseReliability

theorem sampled_edge_count {n : ℕ} (A B : Finset (Cube n)) (sub : B⊆A) (z : Cube n)
    (i : Fin n) (zi : z i=1) :
    2*groupCount (edgeStarts A z i) (ends z) B=(representatives B z).card := by
  have eq : (edgeStarts A z i).filter (fun x => ends z x⊆B)=edgeStarts B z i := by
    ext x
    simp only [edgeStarts,ends,representatives,mem_filter,insert_subset_iff,singleton_subset_iff]
    constructor
    · tauto
    · rintro ⟨⟨u,v⟩,r⟩
      exact ⟨⟨⟨sub u,sub v⟩,r⟩,u,v⟩
  simpa only [groupCount,eq] using edge_size B z i zi

theorem singleton_count {G : Type*} [DecidableEq G] (A B : Finset G) (sub : B⊆A) :
    groupCount A (fun x => {x}) B = B.card := by
  have eq : A.filter (fun x => ({x}:Finset G)⊆B)=B := by
    ext x
    simp only [mem_filter,singleton_subset_iff]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  simp only [groupCount,eq]

end Green51SparseReliability

#print axioms Green51SparseReliability.sampled_edge_count
#print axioms Green51SparseReliability.singleton_count
