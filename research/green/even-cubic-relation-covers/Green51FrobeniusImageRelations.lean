import Green51FrobeniusPairedTraceRelations

/-! # binary relations defining the image of the joint trace map -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem image_relations (u b : I → K) (w : I → F) :
    w ∈ (modelMap u b).range ↔ ∀ S : Finset I,
      (∑ i ∈ S, (u i)⁻¹) = 0 → (∑ i ∈ S, b i/u i) = 0 → (∑ i ∈ S, w i) = 0 := by
  constructor
  · rintro ⟨p,rfl⟩ S hr hb
    rw [← subset_eval]
    exact (vanishing_subset u b S).mpr ⟨hr,hb⟩ p
  · intro tests
    by_contra no
    obtain ⟨l,nonzero,ann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
    obtain ⟨S,rfl⟩ := all_subsets l
    have zero (p : K×K) : subsetForm S (modelMap u b p) = 0 := by
      have mem : subsetForm S (modelMap u b p) ∈ (modelMap u b).range.map (subsetForm S) :=
        ⟨_,⟨p,rfl⟩,rfl⟩
      simpa only [ann,Submodule.mem_bot] using mem
    obtain ⟨hr,hb⟩ := (vanishing_subset u b S).mp zero
    exact nonzero ((subset_eval S w).trans (tests S hr hb))

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.image_relations
