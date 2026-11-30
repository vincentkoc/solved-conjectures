import Mathlib

/-! # Two incidence moments for a family of gap witnesses -/

namespace Green32GapTestMoments

open Finset
open scoped Classical

variable {ι X : Type*} [DecidableEq X]

noncomputable def weight (I : Finset ι) (V : ι → Finset X) (x : X) : ℕ :=
  ∑ i ∈ I, if x ∈ V i then 1 else 0

theorem indicator_sum (U V : Finset X) (h : V⊆U) :
    (∑ x ∈ U, if x ∈ V then 1 else 0) = V.card := by
  simp [← sum_filter, inter_eq_right.mpr h]

theorem first (I : Finset ι) (V : ι → Finset X) :
    ∑ x ∈ I.biUnion V, weight I V x = ∑ i ∈ I,(V i).card := by
  unfold weight
  rw [sum_comm]; apply sum_congr rfl
  intro i hi; exact indicator_sum _ _ (subset_biUnion_of_mem V hi)

theorem second (I : Finset ι) (V : ι → Finset X) :
    ∑ x ∈ I.biUnion V,(weight I V x)^2 = ∑ i ∈ I,∑ j ∈ I,(V i ∩ V j).card := by
  classical
  let w (i : ι) (x : X) : ℕ := if x∈V i then 1 else 0
  have pr (i j : ι) (x : X) : w i x*w j x = if x∈V i ∩ V j then 1 else 0 := by
    by_cases a : x∈V i <;> by_cases b : x∈V j <;> simp [w,a,b]
  change ∑ x ∈ I.biUnion V,(∑ i ∈ I,w i x)^2 = _
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i hi
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  simp_rw [pr]
  exact indicator_sum _ _ ((inter_subset_left).trans (subset_biUnion_of_mem V hi))

theorem support (I : Finset ι) (V : ι → Finset X) :
    (∑ i∈I,(V i).card)^2 ≤ (I.biUnion V).card*(∑ i∈I,∑ j∈I,(V i ∩ V j).card) := by
  rw [← first,← second]
  exact sq_sum_le_card_mul_sum_sq

theorem profile (I : Finset ι) (V : ι → Finset X) {A B : ℕ}
    (single : ∀ i∈I,(V i).card=A) (pair : ∀ i∈I,∀ j∈I,i≠j → (V i ∩ V j).card ≤ B) :
    (I.card*A)^2 ≤ (I.biUnion V).card * (I.card*A + I.card*(I.card-1)*B) := by
  classical
  have rows (i) (hi : i∈I) :
      ∑ j∈I,(V i ∩ V j).card ≤ A+(I.card-1)*B := by
    rw [← add_sum_erase _ _ hi,inter_self,single i hi]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _j∈I.erase i,B := by
        apply sum_le_sum; intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        exact pair i hi j mem ne.symm
      _ = _ := by simp [card_erase_of_mem hi]
  have hi := support I V
  rw [sum_congr rfl single] at hi
  simp only [sum_const,nsmul_eq_mul] at hi
  apply hi.trans (Nat.mul_le_mul_left _ ?_)
  exact (sum_le_sum rows).trans_eq (by simp [Nat.mul_add,Nat.mul_assoc])

end Green32GapTestMoments

#print axioms Green32GapTestMoments.profile
