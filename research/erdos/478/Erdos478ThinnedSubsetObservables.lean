import Erdos478NestedSubsetThinning
import Mathlib.Data.Real.Basic

/-! The final subset after two retention steps has retention parameter
equal to the product, for every observable of the final subset. -/
open Finset
namespace Erdos478.SampledRepeats
open IndexRestrictions
variable {α : Type*} [DecidableEq α]

noncomputable def weighted (V : Finset α) (x : ℝ) (g : Finset α → ℝ) :=
  ∑ J∈V.powerset,subsetWeight V J x (1-x)*g J

theorem compose_weighted (V : Finset α) (x y : ℝ) (g : Finset α → ℝ) :
    weighted V x (fun J ↦ weighted J y g)=weighted V (x*y) g := by
  have swap (J A : Finset α) : J∈V.powerset ∧ A∈J.powerset ↔ J∈supersetsIn V A ∧ A∈V.powerset := by
    simp only [supersetsIn,mem_filter,mem_powerset]
    exact ⟨fun ⟨j,a⟩ ↦ ⟨⟨j,a⟩,a.trans j⟩,fun ⟨⟨j,a⟩,_⟩ ↦ ⟨j,a⟩⟩
  unfold weighted
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm' swap]
  apply sum_congr rfl
  intro A hA
  rw [←sum_mul,intermediate_weight (mem_powerset.mp hA)]

omit [DecidableEq α] in
theorem weights_nonnegative (V J : Finset α) {x : ℝ} (hx : 0≤x) (h1 : x≤1) :
    0≤subsetWeight V J x (1-x) := mul_nonneg (pow_nonneg hx _) (pow_nonneg (sub_nonneg.mpr h1) _)

omit [DecidableEq α] in
theorem weighted_mono (V : Finset α) {x : ℝ} (hx : 0≤x) (h1 : x≤1) {f g : Finset α → ℝ}
    (le : ∀ J⊆V,f J≤g J) : weighted V x f≤weighted V x g :=
  sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left (le J (mem_powerset.mp hJ)) (weights_nonnegative V J hx h1)

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.compose_weighted
#print axioms Erdos478.SampledRepeats.weighted_mono
