import Mathlib

/-! Centering a mixed moment at different means in its individual
positions, with an explicit cost for errors in its raw submoments. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

def centered {ι : Type*} (I : Finset ι) (μ : ι→ℝ) (M : Finset ι→ℝ) :=
  ∑ T∈I.powerset,M T*∏ i∈I\T,-μ i

theorem centered_sum {ι α : Type*} (I : Finset ι) (P : Finset α)
    (w : α→ℝ) (v : α→ι→ℝ) (μ : ι→ℝ) :
    ∑ p∈P,w p*∏ i∈I,(v p i-μ i) =
      centered I μ (fun T => ∑ p∈P,w p*∏ i∈T,v p i) := by
  simp only [sub_eq_add_neg,prod_add,mul_sum,centered,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro p _
  ring

theorem centered_error {ι : Type*} (I : Finset ι) (μ : ι→ℝ) (F G : Finset ι→ℝ)
    (D : ℝ) (close : ∀ T∈I.powerset,|F T-G T|≤D) :
    |centered I μ F-centered I μ G|≤D*∏ i∈I,(1+|μ i|) := by
  simp only [centered,← sum_sub_distrib,← sub_mul]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ T∈I.powerset,D*∏ i∈I\T,|μ i| := by
      apply sum_le_sum
      intro T hT
      rw [abs_mul,Finset.abs_prod]
      simp only [abs_neg]
      exact mul_le_mul_of_nonneg_right (close T hT) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      rw [←mul_sum,prod_add]
      simp

#print axioms centered_sum
#print axioms centered_error
end
end CunninghamChain.OrbitMoments
