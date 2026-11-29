import Green51FiveRowTests

/-! # Covering normalized triangle-free columns -/

namespace Green51BooleanTable
open Finset
theorem normalized (S:Finset V) (unitIn:∀ i,unit i∈S) (nz:0∉S)
    (tri:∀ x∈S,∀ y∈S,x+y∉S) : ∃ R⊆range 16,model R=S := by
  classical
  let R := (range 16).filter (fun j => extra j∈S)
  refine ⟨R,filter_subset _ _,?_⟩
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with u|j
    · obtain ⟨i,_,rfl⟩ := mem_image.mp u;exact unitIn i
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp j;exact (mem_filter.mp hi).2
  · intro hx
    rcases normal_values x with z|⟨i,rfl⟩|⟨i,j,_,rfl⟩|⟨j,rfl⟩
    · exact (nz (z ▸ hx)).elim
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact (tri _ (unitIn i) _ (unitIn j) hx).elim
    · exact mem_union_right _ (mem_image.mpr ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt,hx⟩,rfl⟩)

theorem zero_sum_cover (S:Finset V) (unitIn:∀ i,unit i∈S) (nz:0∉S)
    (tri:∀ x∈S,∀ y∈S,x+y∉S) (valid:ValidRows S) :
    ∃ A B:Finset V,A∪B=S ∧ (∑ u∈A,u)=0 ∧ (∑ u∈B,u)=0 := by
  obtain ⟨R,sub,rfl⟩ := normalized S unitIn nz tri
  obtain ⟨⟨a,b⟩,mem,ok⟩ := find_pattern _ (valid_lower sub valid)
  exact ⟨cutSites R a,cutSites R b,covers (mask_disjoint _ mem) (pattern_rows R sub ok),
    cut_sum sub _,cut_sum sub _⟩
end Green51BooleanTable

#print axioms Green51BooleanTable.normalized
#print axioms Green51BooleanTable.zero_sum_cover
