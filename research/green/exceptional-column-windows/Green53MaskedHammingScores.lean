import Green53RetainedColumnCounts
import Green53HeavyRowVariance
import Green53ParityBoxCounts

/-! # Reading a subset of basis coordinates along a translated input subcube -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings
open Green53Threshold Green53HeavyBasisWindows
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def signedWeight (b : V J ≃ₗ[F] V J) (c z:V J) (j:J) :=
  spin (c j)*spin (b z j)

theorem signedWeight_bound (b : V J ≃ₗ[F] V J) (c z:V J) (j:J) : |signedWeight b c z j|≤1 := by
  by_cases h:c j=0 <;> by_cases e:b z j=0 <;> norm_num [signedWeight,spin,h,e]

theorem masked_projection (b : I → V J ≃ₗ[F] V J) (c:I → V J) (z y:V J)
    (L:Finset J) (S:I → Finset J) (i:I) :
    sample (selected_rows b L S)
      (coefficient (S i) (fun j => mask L (row (b i) j)) (signedWeight (b i) (c i) z)) y =
    partialSum (S i) (c i) (b i (z+mask L y)) := by
  classical
  unfold sample
  rw [sum_projection _ _ _ _ _ (fun j hj => selected_mem b L S hj)]
  unfold partialSum
  apply sum_congr rfl
  intro j _
  rw [form_mask,row_eval,map_add,Pi.add_apply]
  simp only [signedWeight,spin_as_int,Green51Hadamard.sign_add,Int.cast_mul,mul_assoc]

theorem scaled_projection (b : I → V J ≃ₗ[F] V J) (c:I → V J) (z y:V J) (h:ℝ)
    (L:Finset J) (S:I → Finset J) (i:I) :
    vectorScore (selected_rows b L S) (fun i r =>
      coefficient (S i) (fun j => mask L (row (b i) j)) (signedWeight (b i) (c i) z) r/h) y i =
    partialSum (S i) (c i) (b i (z+mask L y))/h := by
  change (∑ r∈selected_rows b L S, (_/h)*(Green51Hadamard.sign (form r y):ℝ))=_
  simp only [div_mul_eq_mul_div,←sum_div]
  rw [←masked_projection b c z y L S i]
  rfl

theorem full_reading (b : V J ≃ₗ[F] V J) (c x:V J) (S:Finset J) :
    partialSum S c (b x)+partialSum (Sᶜ : Finset J) c (b x) =
      (Fintype.card J:ℝ)-2*(hammingDist (b x) c:ℝ) := by
  rw [←Green53AlignedBallPatterns.spin_distance]
  exact sum_add_sum_compl S _
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.signedWeight
#print axioms Green53ExceptionalColumns.signedWeight_bound
#print axioms Green53ExceptionalColumns.masked_projection
#print axioms Green53ExceptionalColumns.scaled_projection
#print axioms Green53ExceptionalColumns.full_reading
