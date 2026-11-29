import Green53HeavyCoordinateMass
import Green53HammingDistanceVariance

/-! # Variance of the output rows supported on heavy inputs -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53Threshold Green53SparseFrameReadings
open Green53AlignedGaussianWindows (spin_covariance)
open scoped Classical
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

noncomputable def partialSum (V : Finset J) (c x : J → F) : ℝ :=
  ∑ j∈V, spin (c j)*spin (x j)

theorem partial_variance (V : Finset J) (c : J → F) :
    ∑ x : J → F, (partialSum V c x)^2=(V.card:ℝ)*2^Fintype.card J := by
  classical
  have term (x : J → F) : (partialSum V c x)^2 =
      ∑ i∈V,∑ j∈V,(spin (c i)*spin (c j))*(spin (x i)*spin (x j)) := by
    simp only [partialSum,sq,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [term]
  rw [sum_comm]
  have unit (i:J) : spin (c i)*spin (c i)=1 := by
    by_cases h:c i=0 <;> norm_num [spin,h]
  calc
    _ = ∑ _i∈V,(2:ℝ)^Fintype.card J := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      simp only [←mul_sum,spin_covariance,mul_ite,mul_zero,sum_ite_eq,hi,if_true,unit,one_mul]
    _ = _ := by simp

noncomputable def heavyScore (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (H : Finset J) (z : I×P) (x : J → F) : ℝ :=
  partialSum (Green53ThinBasisPeeling.internalRows (rowSupport (b z.1)) H)
    (c z.1+b z.1 (p z.2)) (b z.1 x)

theorem heavy_variance (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (H : Finset J) (z : I×P) :
    ∑ x : J → F, (heavyScore b c p H z x)^2 ≤ (H.card:ℝ)*2^Fintype.card J := by
  classical
  let V := Green53ThinBasisPeeling.internalRows (rowSupport (b z.1)) H
  let c' := c z.1 + b z.1 (p z.2)
  have pull := (b z.1).toEquiv.sum_comp (fun y => (partialSum V c' y)^2)
  calc
    _ = ∑ y : J → F, (partialSum V c' y)^2 := pull
    _ = (V.card:ℝ)*2^Fintype.card J := partial_variance V c'
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Green53ThinBasisPeeling.internal_rank (b z.1) H) (by positivity)

theorem heavy_stable (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (H : Finset J) (z : I×P) (x y : J → F) (same : ∀ j∈H,x j=y j) :
    heavyScore b c p H z x = heavyScore b c p H z y := by
  classical
  apply sum_congr rfl
  intro j hj
  have eq : b z.1 x j=b z.1 y j := by
    rw [row_evaluation,row_evaluation (b z.1) y]
    exact sum_congr rfl fun h hs => same h ((mem_filter.mp hj).2 hs)
  rw [eq]
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.partialSum
#print axioms Green53HeavyBasisWindows.partial_variance
#print axioms Green53HeavyBasisWindows.heavyScore
#print axioms Green53HeavyBasisWindows.heavy_variance
#print axioms Green53HeavyBasisWindows.heavy_stable
