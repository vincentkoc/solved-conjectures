import Erdos722IntersectionConditionalHits
import Erdos722PartialPairExposure

/-! The diagonal and the three possible intersections of distinct blocks in a triple design. -/
namespace Erdos722.GlobalOverlap
open Finset BlockRefinements
variable {X : Type*} [DecidableEq X]

theorem triple_partition {R : Type*} [AddCommMonoid R] {D : Finset (Finset X)} {k : ℕ}
    (d : D.IsBlockDesign 3 k) (large : 3≤k) {A : Finset X} (ha : A∈D) (f : Finset X→R) :
    ∑ B∈D,f B=f A+∑ i∈range 3,∑ B∈neighbors D A i,f B := by
  have cell (i : ℕ) (hi : i∈range 3) : neighbors D A i=(D.erase A).filter fun B => (B∩A).card=i := by
    ext B
    simp only [neighbors,mem_filter,mem_erase]
    constructor
    · rintro ⟨mem,eq⟩
      refine ⟨⟨?_,mem⟩,eq⟩
      intro same
      subst B
      rw [inter_self,d.1 A ha] at eq
      have := mem_range.mp hi
      omega
    · exact fun h => ⟨h.1.2,h.2⟩
  have grouped : (∑ i∈range 3,∑ B∈neighbors D A i,f B)=∑ B∈D.erase A,f B := by
    calc _ = ∑ i∈range 3,∑ B∈D.erase A,if (B∩A).card=i then f B else 0 := by
               apply sum_congr rfl
               intro i hi
               rw [cell i hi,sum_filter]
         _ = ∑ B∈D.erase A,∑ i∈range 3,if (B∩A).card=i then f B else 0 := sum_comm
         _ = _ := by
               apply sum_congr rfl
               intro B hb
               obtain ⟨ne,mem⟩ := mem_erase.mp hb
               have rk := rank_of_partial (design_uniqueThrough d) mem ha ne
               rw [inter_comm] at rk
               simp [rk]
  rw [grouped,add_comm,sum_erase_add _ _ ha]

theorem triple_rank_sum {D : Finset (Finset X)} {k : ℕ} (d : D.IsBlockDesign 3 k) (large : 3≤k)
    {A : Finset X} (ha : A∈D) (f : ℕ→ℕ) :
    ∑ B∈D,f (B∩A).card=f k+∑ i∈range 3,(neighbors D A i).card*f i := by
  rw [triple_partition d large ha,inter_self,d.1 A ha]
  congr 1
  apply sum_congr rfl
  intro i _
  have eq (B : Finset X) (hb : B∈neighbors D A i) : f (B∩A).card=f i := congrArg f (mem_filter.mp hb).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id]

#print axioms triple_partition
#print axioms triple_rank_sum
end Erdos722.GlobalOverlap
