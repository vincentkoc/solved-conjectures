import ThetaContractedOddIndices
import Mathlib.Algebra.BigOperators.Intervals

/-! Transposition of a strict aspect-ratio cone on odd lattice points. -/
namespace Arxiv.«2501.03234».ThetaAspectColumns
open Finset

def first (Y k : ℕ) := (Y*(2*k+1)+1)/2

theorem mem {Y : ℕ} (hY : 0<Y) (j k : ℕ) :
    k<ThetaContractedOddIndices.cutoff j Y ↔ first Y k≤j := by
  rw [ThetaContractedOddIndices.mem hY]
  unfold first
  omega

theorem first_gt {Y : ℕ} (hY : 0<Y) (k : ℕ) : k<first Y k := by
  unfold first
  have h := Nat.mul_le_mul_right (2*k+1) hY
  omega

theorem transpose {A : Type*} [AddCommMonoid A] {Y : ℕ} (hY : 0<Y) (N J : ℕ) (f : ℕ → ℕ → A) :
    ∑ j∈Ico J N,∑ k∈range (ThetaContractedOddIndices.cutoff j Y), f j k =
    ∑ k∈range N,∑ j∈Ico (max J (first Y k)) N,f j k := by
  have h₁ (j : ℕ) (hj : j∈Ico J N) :
      range (ThetaContractedOddIndices.cutoff j Y)=(range N).filter (fun k => first Y k≤j) := by
    ext k
    have hj' := (mem_Ico.mp hj).2
    have hK := (ThetaContractedOddIndices.edges hY j).2.1
    simp only [mem_range,mem_filter,←mem hY]
    omega
  have h₂ (k : ℕ) : (Ico J N).filter (fun j => first Y k≤j)=Ico (max J (first Y k)) N := by
    ext j;simp
  calc
    _ = ∑ j∈Ico J N,∑ k∈range N,if first Y k≤j then f j k else 0 := by
      apply sum_congr rfl;intro j hj;rw [h₁ j hj,sum_filter]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro k _;rw [←h₂,sum_filter]

#print axioms transpose
#print axioms first_gt
end Arxiv.«2501.03234».ThetaAspectColumns
