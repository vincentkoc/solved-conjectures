import Erdos478BinomialMaskThinning
import Erdos478SmoothedSupportScores
import Erdos478TruncatedResidualNorm

/-! Estimate distinct labels by summing the smoothed score over observed
labels. Its bias is controlled without knowing the missing labels. -/
namespace Erdos478.BinomialReadout
open Finset SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def estimate (s : ℝ) (k : ℕ) (f : α → β) (J : Finset α) :=
  ∑ y∈J.image f,score s k (J.filter (fun i ↦ f i=y)).card

omit [DecidableEq α] in
theorem estimate_over {J V : Finset α} (sub : J⊆V) (s : ℝ) (k : ℕ) (f : α → β) :
    estimate s k f J=∑ y∈V.image f,score s k (J.filter (fun i ↦ f i=y)).card := by
  apply sum_subset (image_subset_image sub)
  intro y _ no
  have empty : J.filter (fun i ↦ f i=y)=∅ := filter_eq_empty_iff.mpr fun i hi eq ↦ no (mem_image.mpr ⟨i,hi,eq⟩)
  rw [empty,card_empty,score_zero]

theorem estimate_mean (V : Finset α) (s : ℝ) (k : ℕ) (f : α → β) :
    weighted V s (estimate s k f)=∑ y∈V.image f,trials s (V.filter (fun i ↦ f i=y)).card (score s k) := by
  rw [ThinnedImages.mask_congr V s (fun J sub ↦ estimate_over sub s k f),ThinnedImages.mask_sum]
  exact sum_congr rfl fun y _ ↦ count_trials V s (fun i ↦ f i=y) _

theorem fiber_bias {s : ℝ} (pos : 0<s) (hi : s≤1) (k : ℕ) {b : ℕ} (occupied : 0<b) :
    |trials s b (score s k)-1|≤(1-s)^(k+1)*Real.sqrt b := by
  obtain ⟨n,rfl⟩ : ∃ n,b=n+1 := ⟨b-1,by omega⟩
  have lo := sub_nonneg.mpr hi
  have upper : 1-s≤1 := by linarith
  rw [expected_positive pos.ne',sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg lo,pow_succ']
  push_cast
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (residual_point lo upper k n) lo

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.estimate
#print axioms Erdos478.BinomialReadout.estimate_over
#print axioms Erdos478.BinomialReadout.estimate_mean
#print axioms Erdos478.BinomialReadout.fiber_bias
