import Erdos478FiberScoreExpectations
import Erdos478PopulationMaskConcentration

/-! Toggling a sampled index changes the extrapolator in just one
occupied or newly occupied residue class. -/
namespace Erdos478.ThinnedImages
open Finset Polynomial SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem estimate_steps (V : Finset α) (f : α → β) (q s : ℝ) {T : ℝ[X]} (one : T.eval 1=1)
    (range : ∀ j∈T.support,0≤escapeBase q s j ∧ escapeBase q s j≤1) :
    boundedSteps V (estimate f T q s) (∑ j∈T.support,|T.coeff j|) := by
  intro J sub i hi absent
  rw [estimate_on (insert_subset hi sub) f one,estimate_on sub f one,←sum_sub_distrib]
  rw [sum_eq_single (f i)]
  · rw [filter_insert,if_pos rfl,card_insert_of_notMem (fun h ↦ absent (mem_filter.mp h).1)]
    exact score_step T q s _ range
  · intro y _ ne
    rw [filter_insert,if_neg (Ne.symm ne),sub_self]
  · exact fun no ↦ (no (mem_image.mpr ⟨i,hi,rfl⟩)).elim

theorem cutoff_steps (V : Finset α) (f : α → β) {k : ℕ} (pos : 0<k) (m : ℕ) {s : ℝ} (sp : 0<s)
    (enough : ((2*k*m:ℕ):ℝ)*(1-mesh k)≤s) :
    boundedSteps V (estimate f (cutoff k m) (mesh k) s) (3^(2*k*m)) := by
  have rg (j : ℕ) (h : j∈(cutoff k m).support) := base_range (mesh_mem pos).1 (mesh_mem pos).2 sp
    ((mul_le_mul_of_nonneg_right (show (j:ℝ)≤((2*k*m:ℕ):ℝ) by exact_mod_cast (le_natDegree_of_mem_supp _ h).trans (cutoff_degree k m))
      (sub_nonneg.mpr (mesh_mem pos).2)).trans enough)
  intro J sub i hi absent
  exact (estimate_steps V f (mesh k) s (cutoff_one k m) rg J sub i hi absent).trans (cutoff_mass k m)

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.estimate_steps
#print axioms Erdos478.ThinnedImages.cutoff_steps
