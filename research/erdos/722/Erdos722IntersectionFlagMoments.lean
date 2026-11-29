import Erdos722SignedSteinerObstruction

/-! Mendelsohn's triangular equations from the counts of flags through subsets of a block. -/
namespace Erdos722.GlobalOverlap
open Finset
variable {X : Type*} [DecidableEq X]

theorem subset_overlap_count (D : Finset (Finset X)) (A : Finset X) (j : ℕ) :
    ∑ B∈D,(B∩A).card.choose j=∑ I∈A.powersetCard j,(D.filter (I⊆·)).card := by
  have eq (B : Finset X) : (B∩A).powersetCard j=(A.powersetCard j).filter (·⊆B) := by
    ext I
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  simp_rw [←card_powersetCard,eq,card_filter]
  rw [sum_comm]

theorem flag_moment {v t k j : ℕ} {D : Finset (Finset (Fin v))} (d : D.IsBlockDesign t k)
    (A : Finset (Fin v)) (jt : j≤t) :
    (k-j).choose (t-j)*(∑ B∈D,(B∩A).card.choose j)=A.card.choose j*(v-j).choose (t-j) := by
  rw [subset_overlap_count,mul_sum]
  have row (I : Finset (Fin v)) (hi : I∈A.powersetCard j) :
      (k-j).choose (t-j)*(D.filter (I⊆·)).card=(v-j).choose (t-j) := by
    have size := (mem_powersetCard.mp hi).2
    simpa only [size] using IntegralDesign.flag_count d I (size.le.trans jt)
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard]

#print axioms subset_overlap_count
#print axioms flag_moment
end Erdos722.GlobalOverlap
