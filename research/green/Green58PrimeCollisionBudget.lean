import Green58ReflectedResidueProfiles

/-! Logarithmically weighted collision budgets for two finite sets with prime sums. -/

namespace Green58PrimeCollisionBudget
open Finset Real Green58PrimeSumMatching Arxiv.«2211.10788».HosoyaLargerSieve
open scoped Classical
noncomputable section

def selfCount (S : Finset ℕ) (p : ℕ) : ℝ := ∑ a ∈ S, ∑ b ∈ S, matched p a b
def theta (Q : ℕ) : ℝ := ∑ p ∈ Q.primesLE, log p

theorem same_budget {X Q : ℕ} (S : Finset ℕ) (inside : S ⊆ range X) :
    ∑ p ∈ Q.primesLE, selfCount S p*log p ≤
      (S.card:ℝ)^2*log X+S.card*theta Q := by
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ Q.primesLE, matched p a b*log p := by
      simp only [selfCount, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (log X+if a=b then theta Q else 0) := by
      exact sum_le_sum fun a ha => sum_le_sum fun b hb => pair_weight
        (mem_range.mp (inside ha)) (mem_range.mp (inside hb))
    _ = _ := by
      have row (a : ℕ) (ha : a ∈ S) :
          (∑ b ∈ S, (log X+if a=b then theta Q else 0)) = S.card*log X+theta Q := by
        simp [sum_add_distrib, ha]
      rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
      ring

theorem cross_budget {Q : ℕ} (A B : Finset ℕ)
    (prime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime) :
    ∑ p ∈ Q.primesLE, (matchCount A B p:ℝ)*log p ≤ (min A.card B.card:ℕ)*theta Q := by
  rw [theta, mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (size_bound A B (Nat.prime_of_mem_primesLE hp) prime)) (log_natCast_nonneg p)

#print axioms Green58PrimeCollisionBudget.selfCount
#print axioms Green58PrimeCollisionBudget.theta
#print axioms Green58PrimeCollisionBudget.same_budget
#print axioms Green58PrimeCollisionBudget.cross_budget

end
end Green58PrimeCollisionBudget
