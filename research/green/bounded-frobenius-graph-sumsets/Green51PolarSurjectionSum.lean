import Green51PolarAssignmentSum
import Green51PolarAssignmentBijections
import Mathlib.Data.Fintype.Perm

/-! # Reindexing the polarization by bijections between factors and directions -/


open Finset Fintype
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing K] [CharP K 2]

theorem vanishing_assignment_sum (v : J → Option I → K) (lt : Fintype.card J < Fintype.card I) :
    (∑ T : Finset I,∏ j, ∑ i∈choices T,v j i) = 0 := by
  rw [assignment_sum]
  simp [smaller_misses _ lt]

theorem bijection_sum (v : J → Option I → K) (eq : Fintype.card J = Fintype.card I) :
    (∑ T : Finset I,∏ j, ∑ i∈choices T,v j i) = ∑ e : J ≃ I,∏ j,v j (some (e j)) := by
  classical
  let tag := fun (e : J ≃ I) (j : J) => some (e j)
  have inj : Function.Injective tag := by
    intro e g he
    exact Equiv.ext (fun j => Option.some.inj (congrFun he j))
  have seteq : (univ.filter (fun f : J → Option I => used f = univ)) = univ.image tag := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_image,used_bijection _ eq]
    exact exists_congr (fun e => eq_comm)
  rw [assignment_sum,←sum_filter,seteq,sum_image (fun _ _ _ _ he => inj he)]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.vanishing_assignment_sum
#print axioms Green51ReducedTrace.bijection_sum
