import Erdos722FoldedPairIntersections

/-! The complete histogram of the number of systems containing a four-set. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

noncomputable def stratum (K : Type*) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :=
  (quartets K).filter fun B ↦ (labels B).card = j

omit [CharP K 2] in
theorem stratum_five : stratum K 5 = fiveFamily K := by
  ext B
  rw [stratum, mem_filter,mem_fiveFamily]
  simp [quartets]

theorem histogram :
    (stratum K 1).card+(stratum K 2).card+(fiveFamily K).card = (Fintype.card K).choose 4 ∧
    (stratum K 1).card+2*(stratum K 2).card+5*(fiveFamily K).card =
      (Fintype.card K+1)*(row (∞ : OnePoint K)).card := by
  classical
  let I (j : ℕ) (B : Finset K) : ℕ := if (labels B).card = j then 1 else 0
  have cnt (j : ℕ) : (∑ B ∈ quartets K, I j B) = (stratum K j).card :=
    (card_filter _ _).symm
  have local₁ (B : Finset K) (hB : B ∈ quartets K) : I 1 B+I 2 B+I 5 B = 1 := by
    rcases one_two_five B (mem_powersetCard.mp hB).2 with h|h|h <;> simp [I,h]
  have local₂ (B : Finset K) (hB : B ∈ quartets K) :
      I 1 B+2*I 2 B+5*I 5 B = (labels B).card := by
    rcases one_two_five B (mem_powersetCard.mp hB).2 with h|h|h <;> simp [I,h]
  have h₁ := sum_congr (s₁ := quartets K) rfl local₁
  have h₂ := sum_congr (s₁ := quartets K) rfl local₂
  simp only [sum_add_distrib,←mul_sum,cnt,stratum_five,total_labels] at h₁ h₂
  exact ⟨by simpa [quartets] using h₁,h₂⟩

#print axioms histogram
end Erdos722.FoldedSystems
