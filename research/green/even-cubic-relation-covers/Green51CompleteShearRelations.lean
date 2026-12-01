import Green51TripleShearCoordinates
import Green51FiniteRelationPivots

/-! # completion of a subset equation at one admissible leading term -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

def rowVector (p : Kˣ×K) : K×K := ((p.1:K),p.2)

theorem inj_vector : Function.Injective (rowVector (K := K)) := by
  intro a b eq
  exact Prod.ext (Units.ext (congrArg (Prod.fst : K×K → K) eq)) (congrArg (Prod.snd : K×K → K) eq)

noncomputable def restVector (S : Finset I) (i : I) (x : I → Kˣ×K) : K×K :=
  ∑ j ∈ S.erase i,rowVector (x j)

noncomputable def completeVector (S : Finset I) (i : I) (x : I → Kˣ×K)
    (h : (restVector S i x).1 ≠ 0) : I → Kˣ×K :=
  Function.update x i (Units.mk0 _ h,(restVector S i x).2)

theorem complete_away (S : Finset I) (i : I) (x : I → Kˣ×K)
    (h : (restVector S i x).1 ≠ 0) (j : I) (ne : j ≠ i) : completeVector S i x h j = x j := by
  simp [completeVector,ne]

theorem complete_sum (S : Finset I) (i : I) (hi : i ∈ S) (x : I → Kˣ×K)
    (h : (restVector S i x).1 ≠ 0) : ∑ j ∈ S,rowVector (completeVector S i x h j) = 0 := by
  classical
  have rest : ∑ j ∈ S.erase i,rowVector (completeVector S i x h j) = restVector S i x :=
    sum_congr rfl (fun j hj => congrArg rowVector (complete_away S i x h j (mem_erase.mp hj).1))
  have pivot : rowVector (completeVector S i x h i) = restVector S i x := by
    simp [completeVector,rowVector]
  rw [← add_sum_erase S _ hi,pivot,rest]
  exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)

theorem completion_bound (S : Finset I) (i : I) (hi : i ∈ S) :
    Fintype.card {x : I → Kˣ×K // (restVector S i x).1 ≠ 0} ≤
      Fintype.card {x : I → Kˣ×K // ∑ j ∈ S,rowVector (x j) = 0} * Fintype.card (Kˣ×K) := by
  classical
  let f : {x : I → Kˣ×K // (restVector S i x).1 ≠ 0} →
      {x : I → Kˣ×K // ∑ j ∈ S,rowVector (x j) = 0} × (Kˣ×K) :=
    fun x => (⟨completeVector S i x.val x.property, complete_sum S i hi x.val x.property⟩,x.val i)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext j
    by_cases hit : j = i
    · subst j
      exact congrArg Prod.snd eq
    · have same := congrFun (congrArg Subtype.val (congrArg Prod.fst eq)) j
      change completeVector S i x.val x.property j = completeVector S i y.val y.property j at same
      simpa only [complete_away S i _ _ j hit] using same
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f inj

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.inj_vector
#print axioms Green51EvenRelationCovers.complete_away
#print axioms Green51EvenRelationCovers.complete_sum
#print axioms Green51EvenRelationCovers.completion_bound
