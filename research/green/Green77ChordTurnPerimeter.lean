import Mathlib

/-! A closed polygon in a ball has length at most its radius times the
sum of the differences of successive unit edge directions. A permutation
permits one or more closed components and places no condition on crossings. -/

open Finset NormedSpace
open scoped RealInnerProductSpace

namespace Green77ChordTurnPerimeter

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def edge (σ : Equiv.Perm ι) (p : ι → E) (i : ι) := p (σ i)-p i

noncomputable def dir (σ : Equiv.Perm ι) (p : ι → E) (i : ι) := NormedSpace.normalize (edge σ p i)

noncomputable def turn (σ : Equiv.Perm ι) (p : ι → E) (i : ι) := ‖dir σ p (σ.symm i)-dir σ p i‖

theorem inner_direction (x : E) : ⟪x,NormedSpace.normalize x⟫=‖x‖ := by
  by_cases h : x=0
  · simp [h]
  · simp only [NormedSpace.normalize,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr h]

theorem length_identity (σ : Equiv.Perm ι) (p : ι → E) :
    (∑ i,‖edge σ p i‖)=∑ i,⟪p i,dir σ p (σ.symm i)-dir σ p i⟫ := by
  have h (i : ι) : ‖edge σ p i‖=⟪p (σ i),dir σ p i⟫-⟪p i,dir σ p i⟫ := by
    rw [← inner_sub_left]
    exact (inner_direction _).symm
  simp only [h,inner_sub_right,sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp σ (fun j => ⟪p j,dir σ p (σ.symm j)⟫)

theorem perimeter (σ : Equiv.Perm ι) (p : ι → E) (R : ℝ) (bound : ∀ i,‖p i‖≤R) :
    (∑ i,‖edge σ p i‖) ≤ R*∑ i,turn σ p i := by
  rw [length_identity,mul_sum]
  apply sum_le_sum
  intro i _
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _))

end Green77ChordTurnPerimeter
