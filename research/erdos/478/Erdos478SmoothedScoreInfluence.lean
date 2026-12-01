import Erdos478SmoothedFiberExpectation
import Erdos478FiniteMaskTailBounds

/-! A single read changes exactly one score. Its influence bound
depends on the smoothing degree, uniformly in the sampling rate. -/
namespace Erdos478.BinomialReadout
open Finset SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem estimate_steps (V : Finset α) {s : ℝ} (pos : 0<s) (half : s≤1/2) (k : ℕ) (f : α → β) :
    ThinnedImages.boundedSteps V (estimate s k f) (2*3^k) := by
  intro J sub i hi absent
  rw [estimate_over (insert_subset hi sub) s k f,estimate_over sub s k f,←sum_sub_distrib]
  rw [sum_eq_single (f i)]
  · rw [filter_insert,if_pos rfl,card_insert_of_notMem (fun h ↦ absent (mem_filter.mp h).1)]
    exact score_step pos half k _
  · intro y _ ne
    rw [filter_insert,if_neg (Ne.symm ne),sub_self]
  · exact fun no ↦ (no (mem_image.mpr ⟨i,hi,rfl⟩)).elim

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.estimate_steps
