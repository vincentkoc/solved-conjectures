import Erdos722PartialPointLabelling
import Erdos722MatchingIntervalCost
import Erdos722GlobalOverlapMoments

/-! A polynomially growing interval of disjoint intersection sizes for every prescribed pair. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv GlobalOverlap
noncomputable section

theorem disjoint_intersection_interval {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (tp : 0<t) (gap : 2*t<k) (large : 4*k≤v) (j : ℕ) (budget : intervalFactor t k*(j+1)^t<v) :
    ∃ g : Perm (Fin v), common D K g=j ∧
      Set.Pairwise (↑(D.image (map g.toEmbedding)∩K) : Set (Finset (Fin v))) Disjoint := by
  classical
  obtain ⟨half,place,slack⟩ := interval_cost tp budget
  obtain ⟨U,f,sz,num,pair,placed⟩ := aligned_induced_matching design target tp gap large j place
  rw [←sz] at half slack
  obtain ⟨g,_,exact_hits⟩ := extend_prescribed_points design target U f half large gap slack
  have actual : D.image (map g.toEmbedding)∩K=(induced D U).image (map g.toEmbedding) := by
    ext A
    constructor
    · intro h
      obtain ⟨old,inK⟩ := mem_inter.mp h
      obtain ⟨B,b,rfl⟩ := mem_image.mp old
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨b,((exact_hits B b).mp inK).1⟩,rfl⟩
    · intro h
      obtain ⟨B,b,rfl⟩ := mem_image.mp h
      obtain ⟨inD,inside⟩ := mem_filter.mp b
      exact mem_inter.mpr ⟨mem_image_of_mem _ inD,(exact_hits B inD).mpr ⟨inside,placed B b⟩⟩
  refine ⟨g,?_,?_⟩
  · rw [common,actual,card_image_of_injective _ (map_injective _),num]
  · rw [actual]
    intro A a B b ne
    obtain ⟨C,c,rfl⟩ := mem_image.mp a
    obtain ⟨E,e,rfl⟩ := mem_image.mp b
    exact (disjoint_map _).mpr (pair c e (fun h => ne (congrArg (map g.toEmbedding) h)))

#print axioms disjoint_intersection_interval
end
end Erdos722.PrescribedPacking
