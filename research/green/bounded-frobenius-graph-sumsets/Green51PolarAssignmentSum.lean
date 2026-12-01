import Green51PolarSubsetWeights
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Expansion of binary cube sums by assignments of factors -/


open Finset Fintype
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing K]

theorem choose_product (T : Finset I) (v : J → Option I → K) :
    (∏ j, ∑ i∈choices T,v j i) =
      ∑ f : J → Option I, if used f ⊆ T then ∏ j,v j (f j) else 0 := by
  classical
  rw [prod_univ_sum,←sum_filter]
  apply congrArg (fun s : Finset (J → Option I) => ∑ f∈s, ∏ j,v j (f j))
  ext f
  simp only [mem_piFinset,mem_filter,mem_univ,true_and,choices_used]

theorem assignment_sum [CharP K 2] (v : J → Option I → K) :
    (∑ T : Finset I,∏ j, ∑ i∈choices T,v j i) =
      ∑ f : J → Option I, if used f = univ then ∏ j,v j (f j) else 0 := by
  classical
  simp_rw [choose_product]
  rw [sum_comm]
  exact sum_congr rfl (fun f _ => subset_weight (used f) _)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.choose_product
#print axioms Green51ReducedTrace.assignment_sum
