import Erdos722PoissonAtomStability

/-! A finite coupling controls all discrepancies between the two histograms at once. -/
namespace Erdos722.PoissonOverlap
open Finset
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def histogram (X : Ω → ℕ) (j : ℕ) : ℝ := ∑ a : Ω, if X a=j then 1 else 0

theorem histogram_difference (X Y : Ω → ℕ) (S : Finset ℕ) :
    ∑ j∈S, |histogram X j-histogram Y j| ≤
      2*∑ a : Ω, if X a=Y a then (0:ℝ) else 1 := by
  classical
  let I (a j : ℕ) := if a=j then (1:ℝ) else 0
  have atom (a b : ℕ) : ∑ j∈S, |I a j-I b j| ≤ if a=b then 0 else 2 := by
    by_cases eq : a=b
    · simp [eq]
    rw [if_neg eq]
    have nn (x j : ℕ) : 0≤I x j := by dsimp [I];split <;> norm_num
    calc
      _ ≤ ∑ j∈S,(I a j+I b j) := sum_le_sum fun j _ => by
        simpa only [abs_of_nonneg (nn a j),abs_of_nonneg (nn b j)] using abs_sub (I a j) (I b j)
      _ ≤ 2 := by
        rw [sum_add_distrib]
        simp only [I,sum_ite_eq]
        split <;> split <;> norm_num
  calc
    _ = ∑ j∈S, |∑ a : Ω, (I (X a) j-I (Y a) j)| := by simp only [histogram,I,sum_sub_distrib]
    _ ≤ ∑ j∈S,∑ a : Ω, |I (X a) j-I (Y a) j| :=
      sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ a : Ω,∑ j∈S, |I (X a) j-I (Y a) j| := sum_comm
    _ ≤ ∑ a : Ω, if X a=Y a then 0 else 2 := sum_le_sum fun a _ => atom (X a) (Y a)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      split <;> norm_num

#print axioms histogram
#print axioms histogram_difference
end
end Erdos722.PoissonOverlap
