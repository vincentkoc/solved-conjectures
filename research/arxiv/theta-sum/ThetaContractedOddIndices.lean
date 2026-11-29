import Mathlib.Tactic

/-! Exact count of positive odd numerators satisfying the contracted triangle inequality. -/
namespace Arxiv.«2501.03234».ThetaContractedOddIndices

def cutoff (j Y : ℕ) := (2*j+Y)/(2*Y)

theorem mem {Y : ℕ} (hY : 0<Y) (j k : ℕ) :
    k<cutoff j Y ↔ Y*(2*k+1)<2*j+1 := by
  unfold cutoff
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le (by positivity)]
  have h : (k+1)*(2*Y)=Y*(2*k+1)+Y := by ring
  change (k+1)*(2*Y)≤2*j+Y ↔ _
  rw [h]
  omega

theorem edges {Y : ℕ} (hY : 0<Y) (j : ℕ) :
    j/Y≤cutoff j Y ∧ cutoff j Y≤j ∧ 2*j+1≤Y*(2*cutoff j Y+1) := by
  have h₁ := Nat.div_mul_le_self j Y
  refine ⟨?_,?_,?_⟩
  · unfold cutoff
    rw [Nat.le_div_iff_mul_le (by positivity)]
    nlinarith only [h₁,Nat.zero_le Y]
  · by_contra! h
    have h₂ := (mem hY j j).mp h
    have h₃ := Nat.mul_le_mul_right (2*j+1) hY
    omega
  · exact le_of_not_gt (fun h => (Nat.lt_irrefl _ ((mem hY j _).mpr h)))

#print axioms mem
#print axioms edges
end Arxiv.«2501.03234».ThetaContractedOddIndices
