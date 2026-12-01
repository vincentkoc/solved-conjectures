import Green51OneShearRelationSize
import Green51DistinctRelationPivots

/-! # a pair of unequal candidate supports fixes at least two sampled rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem mem_relation (S : Finset I) (x : I → Kˣ×K) :
    x ∈ relationEvent S ↔ ∑ a ∈ S,rowVector (x a) = 0 := by
  simp [relationEvent]

theorem oriented_overlap (S T : Finset I) (i j : I) (hi : i ∈ S) (out : i ∉ T) (hj : j ∈ T) :
    ((relationEvent (K := K) S) ∩ relationEvent T).card ≤ Fintype.card (Kˣ×K)^(Fintype.card I-2) := by
  classical
  have bound := two_extensions S T i j hi out hj (rowVector (K := K)) inj_vector (0 : K×K) 0
  apply le_trans _ bound
  apply card_le_card
  intro x hx
  have hs := (mem_relation S x).mp (mem_inter.mp hx).1
  have ht := (mem_relation T x).mp (mem_inter.mp hx).2
  let P := fun w : I → Kˣ×K => (∑ a ∈ S,rowVector (w a)) = 0 ∧ (∑ a ∈ T,rowVector (w a)) = 0
  have enter (d : DecidablePred P) : x ∈ @Finset.filter _ P d univ :=
    (@Finset.mem_filter _ P d univ x).mpr ⟨mem_univ x,hs,ht⟩
  exact enter _

theorem relation_overlap (S T : Finset I) (ss : S.Nonempty) (tt : T.Nonempty) (ne : S ≠ T) :
    ((relationEvent (K := K) S) ∩ relationEvent T).card ≤ Fintype.card (Kˣ×K)^(Fintype.card I-2) := by
  classical
  by_cases sub : S ⊆ T
  · have no : ¬ T ⊆ S := fun r => ne (Subset.antisymm sub r)
    obtain ⟨i,hi,out⟩ := not_subset.mp no
    obtain ⟨j,hj⟩ := ss
    rw [inter_comm]
    exact oriented_overlap T S i j hi out hj
  · obtain ⟨i,hi,out⟩ := not_subset.mp sub
    obtain ⟨j,hj⟩ := tt
    exact oriented_overlap S T i j hi out hj

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.mem_relation
#print axioms Green51EvenRelationCovers.oriented_overlap
#print axioms Green51EvenRelationCovers.relation_overlap
