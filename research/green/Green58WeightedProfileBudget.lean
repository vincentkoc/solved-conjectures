import Green58PrimeProfileDefect

/-! The two-set larger sieve with its local profile error retained. -/

namespace Green58WeightedProfileBudget
open Finset Real Green58PrimeSumMatching Green58PrimeCollisionBudget Green58PrimeProfileDefect
open scoped Classical
noncomputable section

def logWeight (Q : ℕ) : ℝ := ∑ p ∈ Q.primesLE, log p/p

def discrepancy (A B : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ p ∈ Q.primesLE, log p/p * defect A B p

theorem decomposition (A B : Finset ℕ) (Q : ℕ) :
    4*(discrepancy A B Q + logWeight Q) =
      (∑ p ∈ Q.primesLE, selfCount A p*log p)/(A.card:ℝ)^2 +
      (∑ p ∈ Q.primesLE, selfCount B p*log p)/(B.card:ℝ)^2 +
      2*(∑ p ∈ Q.primesLE, (matchCount A B p:ℝ)*log p)/(A.card*B.card) := by
  simp only [discrepancy, logWeight, ← sum_add_distrib, mul_sum, sum_div]
  apply sum_congr rfl
  intro p hp
  have ne : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
  dsimp [defect]
  field_simp
  ring

theorem bound {X Q : ℕ} (A B : Finset ℕ) (insideA : A ⊆ range X) (insideB : B ⊆ range X)
    (hA : A.Nonempty) (hB : B.Nonempty) (prime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime) :
    4*(discrepancy A B Q + logWeight Q) ≤
      2*log X + theta Q*(1/A.card + 1/B.card + 2*(min A.card B.card:ℕ)/(A.card*B.card)) := by
  have a : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have b : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have ca := div_le_div_of_nonneg_right (same_budget (Q:=Q) A insideA) (sq_nonneg (A.card:ℝ))
  have cb := div_le_div_of_nonneg_right (same_budget (Q:=Q) B insideB) (sq_nonneg (B.card:ℝ))
  have cross := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cross_budget (Q:=Q) A B prime)
    (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg a.le b.le)
  rw [decomposition]
  refine (add_le_add (add_le_add ca cb) cross).trans_eq ?_
  field_simp
  ring

#print axioms Green58WeightedProfileBudget.logWeight
#print axioms Green58WeightedProfileBudget.discrepancy
#print axioms Green58WeightedProfileBudget.decomposition
#print axioms Green58WeightedProfileBudget.bound

end
end Green58WeightedProfileBudget
