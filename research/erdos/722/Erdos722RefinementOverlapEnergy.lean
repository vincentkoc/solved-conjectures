import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # A finite incidence energy bound for overlaps in a fixed block universe -/
namespace Erdos722.RefinementPacking
open Finset
variable {A X : Type*} [DecidableEq X]

private theorem row_total (U D : Finset X) (sub : D⊆U) :
    (∑ x∈U,if x∈D then 1 else 0) = D.card := by
  rw [←sum_filter]
  simp [filter_mem_eq_inter,inter_eq_right.mpr sub]

private theorem row_joint (U D E : Finset X) (sub : D⊆U) :
    (∑ x∈U,(if x∈D then 1 else 0)*(if x∈E then 1 else 0)) = (D∩E).card := by
  rw [←row_total U (D∩E) (inter_subset_left.trans sub)]
  apply sum_congr rfl
  intro x _
  by_cases d : x∈D <;> by_cases e : x∈E <;> simp [d,e]

/-- Column multiplicities count both the incidences and the ordered common incidences. -/
theorem overlap_energy (W : Finset A) (U : Finset X) (F : A → Finset X)
    (sub : ∀ i∈W,F i ⊆ U) :
    (∑ i∈W,(F i).card)^2 ≤ U.card * ∑ i∈W, ∑ j∈W,(F i ∩ F j).card := by
  let f (x : X) := ∑ i∈W,if x∈F i then 1 else 0
  have first : (∑ x∈U,f x) = ∑ i∈W,(F i).card := by
    unfold f
    rw [sum_comm]
    exact sum_congr rfl fun i hi => row_total U (F i) (sub i hi)
  have second : (∑ x∈U,f x^2) = ∑ i∈W,∑ j∈W,(F i ∩ F j).card := by
    calc _ = ∑ x∈U, ∑ i∈W, ∑ j∈W,(if x∈F i then 1 else 0)*(if x∈F j then 1 else 0) := by
           apply sum_congr rfl
           intro x _
           simp only [f,pow_two,sum_mul,mul_sum]
           rw [sum_comm]
         _ = _ := by
           rw [sum_comm]
           apply sum_congr rfl
           intro i hi
           rw [sum_comm]
           exact sum_congr rfl fun j _ => row_joint U (F i) (F j) (sub i hi)
  simpa only [first,second,Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s:=U) (f:=f))

/-- The diagonal contribution is the row size, with a uniform cap on every other pair. -/
theorem controlled_energy [DecidableEq A] (W : Finset A) (F : A → Finset X) (N D : ℕ)
    (size : ∀ i∈W,(F i).card=N)
    (cap : ∀ i∈W,∀ j∈W,i≠j → (F i ∩ F j).card≤D) :
    (∑ i∈W,∑ j∈W,(F i ∩ F j).card) ≤ W.card*(N+(W.card-1)*D) := by
  calc _ ≤ ∑ _i∈W,(N+(W.card-1)*D) := by
         apply sum_le_sum
         intro i hi
         rw [←add_sum_erase _ _ hi,inter_self,size i hi]
         apply Nat.add_le_add_left
         calc _ ≤ ∑ _j∈W.erase i,D := sum_le_sum fun j hj => cap i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
              _ = _ := by simp [card_erase_of_mem hi]
       _ = _ := by simp

theorem packing_moment [DecidableEq A] (W : Finset A) (U : Finset X) (F : A → Finset X)
    {N D : ℕ} (sub : ∀ i∈W,F i ⊆ U) (size : ∀ i∈W,(F i).card=N)
    (cap : ∀ i∈W,∀ j∈W,i≠j → (F i ∩ F j).card≤D) :
    (W.card*N)^2 ≤ U.card*(W.card*(N+(W.card-1)*D)) := by
  have e := (overlap_energy W U F sub).trans (Nat.mul_le_mul_left _ (controlled_energy W F N D size cap))
  have total : (∑ i∈W,(F i).card)=W.card*N := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr (s₁:=W) rfl size
  simpa only [total] using e

#print axioms overlap_energy
#print axioms packing_moment
end Erdos722.RefinementPacking
