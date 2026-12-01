import Mathlib

/-! The integral second moment of line sizes at a prescribed total, with equality. -/

open Finset

namespace Green19BalancedHoleFibres

variable {ι : Type*} [Fintype ι]

def slack (k t : ℤ) : ℤ := (t-k)*(t-k-1)

theorem slack_nonneg (k t : ℤ) : 0 ≤ slack k t := by
  by_cases h : t≤k
  · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
  · apply mul_nonneg <;> omega

theorem slack_zero (k t : ℤ) : slack k t=0 ↔ t=k ∨ t=k+1 := by
  rw [slack,mul_eq_zero]
  omega

theorem sum_identity (v : ι → ℤ) (k r : ℤ) (total : ∑ i, v i = Fintype.card ι*k+r) :
    (∑ i, (v i)^2)=(Fintype.card ι:ℤ)*k^2+(2*k+1)*r+∑ i,slack k (v i) := by
  have h : (∑ i,slack k (v i))=(∑ i,(v i)^2)-(2*k+1)*(∑ i,v i)+Fintype.card ι*(k^2+k) := by
    unfold slack
    calc _ = ∑ i, ((v i)^2-(2*k+1)*v i+(k^2+k)) := sum_congr rfl (fun _ _ => by ring)
         _ = _ := by simp [sum_add_distrib,sum_sub_distrib,mul_sum]
  rw [total] at h
  linarith only [h]

theorem balanced_iff (v : ι → ℤ) (k : ℤ) :
    (∑ i,slack k (v i))=0 ↔ ∀ i, v i=k ∨ v i=k+1 := by
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ => slack_nonneg k (v i)),
    mem_univ,forall_true_left,slack_zero]

end Green19BalancedHoleFibres
