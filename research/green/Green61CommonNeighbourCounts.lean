import Mathlib

/-! # A finite second-moment bound with a separate weight for every pair of rows -/

open Finset
open scoped Classical

namespace Green61CommonNeighbourCounts

variable {α β : Type*}

noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

noncomputable def degree (A : Finset α) (R : α → β → Prop) (b : β) :=
  ∑ i ∈ A, bit (R i b)

noncomputable def common (B : Finset β) (R : α → β → Prop) (i j : α) :=
  (B.filter fun b => R i b ∧ R j b).card

noncomputable def edges (A : Finset α) (B : Finset β) (R : α → β → Prop) :=
  ∑ b ∈ B, degree A R b

theorem count_common (B : Finset β) (R : α → β → Prop) (i j : α) :
    common B R i j = ∑ b ∈ B, bit (R i b) * bit (R j b) := by
  rw [common,card_filter]
  apply sum_congr rfl
  intro b _
  by_cases hi : R i b <;> by_cases hj : R j b <;> simp [hi,hj,bit]

theorem moment (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ b ∈ B, (degree A R b)^2) = ∑ i ∈ A, ∑ j ∈ A, common B R i j := by
  simp only [degree,sq,sum_mul,mul_sum,count_common]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  exact Nat.mul_comm ..

theorem diagonal (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ i ∈ A, common B R i i) = edges A B R := by
  simp only [count_common,edges,degree]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  by_cases hi : R i b <;> simp [hi,bit]

theorem weighted [DecidableEq α] (A : Finset α) (B : Finset β) (R : α → β → Prop) (w : α → α → ℕ)
    (bound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → common B R i j ≤ w i j) :
    (edges A B R)^2 ≤ B.card * (edges A B R + ∑ i ∈ A, ∑ j ∈ A.erase i, w i j) := by
  calc
    (edges A B R)^2 ≤ B.card * ∑ b ∈ B, (degree A R b)^2 := by
      simpa only [edges,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s:=B) (f:=degree A R)
    _ = B.card * ∑ i ∈ A, ∑ j ∈ A, common B R i j := by rw [moment]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [←diagonal,←sum_add_distrib]
      apply sum_le_sum
      intro i hi
      rw [←sum_erase_add _ _ hi,add_comm]
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro j hj
      exact bound i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm

#print axioms count_common
#print axioms moment
#print axioms diagonal
#print axioms weighted

end Green61CommonNeighbourCounts
