import Green53WalshFrameProjections

/-! # Exact Gaussian variances when the coordinate systems have disjoint parity rows -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Green53SparseFrameReadings Green53Threshold
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

theorem on_row (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ)
    (apart : Function.Injective (fun e:I×J => row (b e.1) e.2))
    (i:I) (j:J) : theta b c z (row (b i) j)=z i*spin (c i j) := by
  classical
  have eq (k:I) (q:J) : row (b k) q=row (b i) j ↔ k=i ∧ q=j := by
    constructor
    · intro same
      have id : (k,q)=(i,j) := apart same
      exact ⟨congrArg Prod.fst id,congrArg Prod.snd id⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [theta,oneWeight,sum_filter,eq]
  rw [sum_eq_single i]
  · simp
  · intro k _ ki
    simp [ki]
  · simp

theorem projection_variance (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ)
    (apart : Function.Injective (fun e:I×J => row (b e.1) e.2)) :
    ∑ r∈rows b,(theta b c z r)^2=(Fintype.card J:ℝ)*∑ i,(z i)^2 := by
  classical
  unfold rows
  rw [sum_image (fun _ _ _ _ h => apart h),Fintype.sum_prod_type]
  simp_rw [on_row b c z apart,mul_pow]
  have unit (y:F) : (spin y)^2=1 := by by_cases h:y=0 <;> simp [spin,h]
  simp only [unit,mul_one,sum_const,nsmul_eq_mul,←mul_sum,card_univ]

theorem normalized_variance (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ)
    (apart : Function.Injective (fun e:I×J => row (b e.1) e.2)) (nz : 0<Fintype.card J) :
    ∑ r∈rows b,(theta b c z r/Real.sqrt (Fintype.card J))^2=∑ i,(z i)^2 := by
  simp_rw [div_pow]
  rw [←sum_div,projection_variance b c z apart,Real.sq_sqrt (by positivity)]
  field_simp
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.on_row
#print axioms Green53WalshSyndromeCounts.projection_variance
#print axioms Green53WalshSyndromeCounts.normalized_variance
