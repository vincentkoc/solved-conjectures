import Erdos722FixedMultiplicityGrowth

/-! # Uniform cubic approximation of every feasible rank and core level -/
namespace Erdos722.UnmarkedClassLaw
open Erdos722.ConjugacyMultiplicity
noncomputable section

theorem global_partition_bounds (n : ℕ) :
    (n-10)^3≤108*partitionCount n ∧ 108*partitionCount n≤(n+28)^3 := by
  constructor
  · by_cases h : 10≤n
    · exact (partition_bounds h).1
    · rw [show n-10=0 by omega];simp
  · calc 108*partitionCount n ≤ 108*partitionCount (n+10) :=
           Nat.mul_le_mul_left _ (partitionCount_mono (by omega))
         _ ≤ _ := (partition_bounds (d:=n+10) (by omega)).2

def errorAllowance (d : ℕ) := 84*d^2+2352*d+21952

theorem partition_error {d n : ℕ} (fit : n≤d) :
    n^3≤108*partitionCount n+errorAllowance d ∧
      108*partitionCount n≤n^3+errorAllowance d := by
  obtain ⟨lo,hi⟩ := global_partition_bounds n
  let m := n-10
  have md : m≤d := by dsimp [m];omega
  change m^3≤_ at lo
  constructor
  · calc n^3 ≤ (m+10)^3 := Nat.pow_le_pow_left (by dsimp [m];omega) 3
         _ = m^3+(30*m^2+300*m+1000) := by ring
         _ ≤ 108*partitionCount n+(30*d^2+300*d+1000) := by gcongr
         _ ≤ _ := by dsimp [errorAllowance];omega
  · calc 108*partitionCount n ≤ (n+28)^3 := hi
         _ = n^3+errorAllowance n := by dsimp [errorAllowance];ring
         _ ≤ _ := by dsimp [errorAllowance];gcongr

#print axioms global_partition_bounds
#print axioms partition_error
end
end Erdos722.UnmarkedClassLaw
