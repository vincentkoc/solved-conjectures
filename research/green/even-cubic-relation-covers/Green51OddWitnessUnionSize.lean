import Green51OddRelationCatalogue
import Green51IndependentShearRelations
import Green51PairUnionLowerEstimate

/-! # two-sided bounds on the number of normalized labelled covers -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def relationUnion (I K : Type*) [Fintype I] [Field K] [Fintype K] [DecidableEq K] :
    Finset (I → Kˣ×K) := (candidates I).biUnion (relationEvent (K := K))

theorem union_size (i : I) :
    let L := 2^(Fintype.card I-1)-Fintype.card I
    let A := Fintype.card (Kˣ×K)
    (relationUnion I K).card ≤ L*A^(Fintype.card I-1) ∧
      L*((A-Fintype.card K)*A^(Fintype.card I-2)) ≤
        (relationUnion I K).card + L.choose 2*A^(Fintype.card I-2) := by
  classical
  let D := candidates I
  let A := Fintype.card (Kˣ×K)
  have large (S : Finset I) (h : S ∈ D) : 2 ≤ S.card := (mem_filter.mp h).2
  have non (S : Finset I) (h : S ∈ D) : S.Nonempty :=
    card_pos.mp (zero_lt_two.trans_le (large S h))
  have upper : (D.biUnion (relationEvent (K := K))).card ≤ D.card*A^(Fintype.card I-1) := calc
    _ ≤ _ := card_biUnion_le ..
    _ ≤ ∑ _ ∈ D,A^(Fintype.card I-1) := sum_le_sum (fun S h => relation_upper S (non S h))
    _ = _ := by simp
  have lower := pair_union_bound D (relationEvent (K := K))
    ((A-Fintype.card K)*A^(Fintype.card I-2)) (A^(Fintype.card I-2)) (by
      intro S hs
      obtain ⟨j,hj,a,ha,ne⟩ := one_lt_card.mp (show 1 < S.card from large S hs)
      exact relation_lower S j a hj (mem_erase.mpr ⟨ne.symm,ha⟩))
    (fun S hs T ht ne => relation_overlap S T (non S hs) (non T ht) ne)
  simpa only [relationUnion,D,A,candidates_card i] using And.intro upper lower

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.union_size
