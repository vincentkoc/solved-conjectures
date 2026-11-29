import Mathlib

/-! # Elementary symmetric masses of sparse binary counts -/

namespace Erdos478.SparseBand
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α]

def coeff (u : α → ℝ) (s : Finset α) (h : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card=h then ∏ i∈t,u i else 0

omit [DecidableEq α] in
theorem coeff_nonneg (u : α → ℝ) (s : Finset α) (h : ℕ) (pos : ∀ i∈s, 0≤u i) :
    0≤coeff u s h := by
  apply sum_nonneg
  intro t ht
  split_ifs
  · exact prod_nonneg (fun i hi => pos i (mem_powerset.mp ht hi))
  · rfl

@[simp] theorem coeff_zero (u : α → ℝ) (s : Finset α) : coeff u s 0 = 1 := by
  simp [coeff]

omit [DecidableEq α] in
@[simp] theorem coeff_empty_succ (u : α → ℝ) (h : ℕ) : coeff u ∅ (h+1)=0 := by simp [coeff]

theorem coeff_insert (u : α → ℝ) {s : Finset α} {i : α} (fresh : i∉s) (h : ℕ) :
    coeff u (insert i s) (h+1)=coeff u s (h+1)+u i*coeff u s h := by
  simp only [coeff,sum_powerset_insert fresh,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hi : i∉t := fun hit => fresh (mem_powerset.mp ht hit)
  rw [card_insert_of_notMem hi,prod_insert hi]
  split_ifs <;> simp_all

theorem coeff_one (u : α → ℝ) (s : Finset α) : coeff u s 1=∑ i∈s,u i := by
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | insert l s fresh ih =>
    rw [show 1=0+1 by rfl,coeff_insert u fresh,coeff_zero,sum_insert fresh]
    simpa only [mul_one,add_comm] using congrArg (·+u l) ih

#print axioms coeff_insert
#print axioms coeff_one
end
end Erdos478.SparseBand
