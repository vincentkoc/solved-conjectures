import Green53WalshFrameRows

/-! # Joint Hamming distance projections on distinct binary characters -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Green53SparseFrameReadings Green53Threshold
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def oneWeight (b : V J ≃ₗ[F] V J) (c : V J) (r : V J) : ℝ :=
  ∑ j∈univ.filter (fun j => row b j=r),spin (c j)

theorem oneWeight_bound (b : V J ≃ₗ[F] V J) (c r : V J) : |oneWeight b c r|≤1 := by
  classical
  by_cases H : ∃ j,row b j=r
  · obtain ⟨j,rfl⟩ := H
    have h (i:J) : row b i=row b j ↔ i=j := (row_injective b).eq_iff
    simp [oneWeight,sum_filter,h,spin]
    split_ifs <;> norm_num
  · push_neg at H
    simp [oneWeight,H]

noncomputable def theta (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ) (r : V J) : ℝ :=
  ∑ i,z i*oneWeight (b i) (c i) r

theorem theta_bound (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ) (r : V J) :
    |theta b c z r|≤∑ i,|z i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (oneWeight_bound (b i) (c i) r) (abs_nonneg (z i))

theorem one_projection (b : I → V J ≃ₗ[F] V J) (c : I → V J) (i : I) (x : V J) :
    ∑ r∈rows b,oneWeight (b i) (c i) r*(Green51Hadamard.sign (form r x):ℝ) =
      (Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ) := by
  classical
  rw [←Green53AlignedBallPatterns.spin_distance]
  unfold oneWeight
  simp_rw [sum_mul]
  let f := fun j:J => spin (c i j)*spin (b i x j)
  calc
    _ = ∑ r∈rows b,∑ j∈univ.filter (fun j => row (b i) j=r),f j := by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro j hj
      rw [←(mem_filter.mp hj).2,row_eval]
      simp only [f,spin_as_int]
    _ = _ := sum_fiberwise_of_maps_to (s:=univ) (t:=rows b) (g:=row (b i))
      (fun j _ => mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩) f

theorem frame_projection (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ) (x : V J) :
    ∑ r∈rows b,theta b c z r*(Green51Hadamard.sign (form r x):ℝ) =
      ∑ i,z i*((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ)) := by
  classical
  unfold theta
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc]
  rw [←mul_sum,one_projection]
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.oneWeight
#print axioms Green53WalshSyndromeCounts.oneWeight_bound
#print axioms Green53WalshSyndromeCounts.theta
#print axioms Green53WalshSyndromeCounts.theta_bound
#print axioms Green53WalshSyndromeCounts.one_projection
#print axioms Green53WalshSyndromeCounts.frame_projection
