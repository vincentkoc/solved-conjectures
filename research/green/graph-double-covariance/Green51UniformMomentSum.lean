import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Summing a finite exchangeable array of second moments -/

open scoped Pointwise

open Finset
namespace Green51GraphDoubleCovariance
open scoped Classical

theorem uniform_square_sum {I Ω : Type*} [Fintype Ω] [DecidableEq I] (S : Finset I)
    (f : Ω→I→ℝ) (d c : ℝ) (diag : ∀ i∈S, ∑ w : Ω, (f w i)^2=d)
    (off : ∀ i∈S, ∀ j∈S, i≠j → ∑ w : Ω, f w i*f w j=c) :
    (∑ w : Ω, (∑ i∈S, f w i)^2)=(S.card:ℝ)*(d+((S.card-1:ℕ):ℝ)*c) := by
  classical
  calc
    _ = ∑ w : Ω, ∑ i∈S, ∑ j∈S, f w i*f w j := by
      apply sum_congr rfl
      intro w _
      rw [sq,sum_mul]
      exact sum_congr rfl fun i _ => mul_sum ..
    _ = ∑ i∈S, ∑ j∈S, ∑ w : Ω, f w i*f w j := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _i∈S, (d+((S.card-1:ℕ):ℝ)*c) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_erase_add S _ hi]
      have eq : (∑ j∈S.erase i, ∑ w : Ω, f w i*f w j)=∑ _j∈S.erase i, c :=
        sum_congr rfl fun j hj => off i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      rw [eq,show (∑ w : Ω, f w i*f w i)=d by simpa only [sq] using diag i hi]
      simp [card_erase_of_mem hi,add_comm]
    _ = _ := by simp <;> ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.uniform_square_sum
