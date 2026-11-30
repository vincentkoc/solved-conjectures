import Green51TwoBitExpansion

/-! # Exact mean support after adding a fixed binary vector -/

open scoped Pointwise

open Finset Green51CircuitMatching
open scoped BigOperators symmDiff Classical
namespace Green51BoundaryRank

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem shifted_coordinate (S : I → Finset V) (T : Finset I) (K : Finset V) {a : V}
    (seen : a∈T.biUnion S) :
    2*(∑ U∈T.powerset,if a∈K ∆ bits S U then 1 else 0)=2^T.card := by
  have half := half_coordinate S seen
  by_cases ak : a∈K
  · have both : (∑ U∈T.powerset,if a∈bits S U then 1 else 0)+
        (∑ U∈T.powerset,if a∈K ∆ bits S U then 1 else 0)=2^T.card := by
      rw [←sum_add_distrib]
      calc _ = ∑ _U∈T.powerset,1 := by
              apply sum_congr rfl
              intro U _
              by_cases hit : a∈bits S U <;> simp [mem_symmDiff,ak,hit]
           _ = _ := by simp
    omega
  · simpa [mem_symmDiff,ak] using half

theorem shifted_card (K H R : Finset V) (sub : H⊆R) :
    (K ∆ H).card=(K\R).card+∑ a∈R,if a∈K ∆ H then 1 else 0 := by
  have outside : (K ∆ H)\R=K\R := by
    ext a
    by_cases ar : a∈R
    · simp [ar]
    · have ah : a∉H := fun ha => ar (sub ha)
      simp [mem_symmDiff,ar,ah]
  have split := card_sdiff_add_card_inter (K ∆ H) R
  rw [outside] at split
  simpa [inter_comm] using split.symm

theorem shifted_mean (S : I → Finset V) (T : Finset I) (K : Finset V) :
    2*(∑ U∈T.powerset,(K ∆ bits S U).card)=2^T.card*((T.biUnion S).card+2*(K\T.biUnion S).card) := by
  classical
  let R := T.biUnion S
  have row (U : Finset I) (hu : U∈T.powerset) :
      (K ∆ bits S U).card=(K\R).card+∑ a∈R,if a∈K ∆ bits S U then 1 else 0 :=
    shifted_card _ _ _ ((bits_subset S U).trans (biUnion_subset_biUnion_of_subset_left S (mem_powerset.mp hu)))
  rw [sum_congr rfl row,sum_add_distrib,Nat.mul_add]
  have total : 2*(∑ U∈T.powerset,∑ a∈R,if a∈K ∆ bits S U then 1 else 0)=R.card*2^T.card := by
    rw [sum_comm,mul_sum]
    calc _ = ∑ _a∈R,2^T.card := sum_congr rfl (fun _ ha => shifted_coordinate S T K ha)
         _ = _ := by simp
  rw [total]
  simp only [sum_const,card_powerset,nsmul_eq_mul]
  change 2*(2^T.card*(K\R).card)+R.card*2^T.card=2^T.card*(R.card+2*(K\R).card)
  ring

end Green51BoundaryRank

#print axioms Green51BoundaryRank.shifted_coordinate
#print axioms Green51BoundaryRank.shifted_card
#print axioms Green51BoundaryRank.shifted_mean
