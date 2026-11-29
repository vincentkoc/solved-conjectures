import Green53ColumnTwinChart
import Green51Hadamard

/-! # Exact quadratic moment of the distance to any centre -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J]

theorem spin_covariance (i j : J) :
    ∑ x : J → F, spin (x i)*spin (x j) = if i=j then (2:ℝ)^Fintype.card J else 0 := by
  classical
  have cast (v : F) : (Green51Hadamard.sign v : ℝ)=spin v := by
    by_cases h : v=0 <;> simp [Green51Hadamard.sign,spin,h]
  by_cases eq : i=j
  · subst j
    have term (x : J → F) : spin (x i)*spin (x i)=1 := by
      by_cases h : x i=0 <;> norm_num [spin,h]
    simp [term,show Fintype.card F=2 by decide]
  · let a : (J → F) →ₗ[F] F := (LinearMap.proj i : (J → F) →ₗ[F] F) + (LinearMap.proj j : (J → F) →ₗ[F] F)
    have ne : a≠0 := by
      intro h
      have z := LinearMap.congr_fun h (Pi.single i (1:F))
      simpa [a,Pi.single_apply,eq,Ne.symm eq] using z
    have ints := Green51Hadamard.character_sum a
    rw [if_neg ne] at ints
    simp only [a,LinearMap.add_apply,LinearMap.proj_apply,Green51Hadamard.sign_add] at ints
    rw [if_neg eq]
    simp only [←cast]
    exact_mod_cast ints

theorem row_variance (c : J → F) :
    ∑ x : J → F, (rowScore c x)^2 = (Fintype.card J:ℝ)*2^Fintype.card J := by
  classical
  have term (x : J → F) : (rowScore c x)^2 =
      ∑ i,∑ j,(spin (c i)*spin (c j))*(spin (x i)*spin (x j)) := by
    simp only [rowScore,sq,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [term]
  rw [sum_comm]
  have unit (i : J) : spin (c i)*spin (c i)=1 := by
    by_cases h : c i=0 <;> norm_num [spin,h]
  calc
    _ = ∑ i:J,(2:ℝ)^Fintype.card J := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [←mul_sum,spin_covariance,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,unit,one_mul]
    _ = _ := by simp
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.spin_covariance
#print axioms Green53AlignedGaussianWindows.row_variance
