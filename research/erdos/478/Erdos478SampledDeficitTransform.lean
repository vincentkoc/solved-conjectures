import Erdos478WeightedLayerFractions

/-! A second thinning turns the probability of a small actual image
deficit into the probability that the thinned sample is injective. -/
open Finset
open scoped Classical
namespace Erdos478.SampledRepeats
open IndexRestrictions FiberLogSurvival BirthdayBounds
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem transform_bound (V : Finset α) (f : α → β) {x y : ℝ}
    (hx : 0≤x) (x1 : x≤1) (hy : 0≤y) (y1 : y≤1) :
    weighted V x (fun J ↦ (1-y)^repeats J f)≤mixture V f (x*y) := by
  rw [←weighted_free,←compose_weighted]
  exact weighted_mono V hx x1 (fun J _ ↦ representative_bound J f hy y1)

theorem threshold_transform (V : Finset α) (f : α → β) (r : ℕ) {x y : ℝ}
    (hx : 0≤x) (x1 : x≤1) (hy : 0≤y) (y1 : y≤1) :
    average V.card x (fractionIn V (fun J ↦ repeats J f≤r))*(1-y)^r≤mixture V f (x*y) := by
  let P (J : Finset α) := repeats J f≤r
  have point (J : Finset α) : event P J*(1-y)^r≤(1-y)^repeats J f := by
    by_cases yes : P J
    · simpa only [event,if_pos yes,one_mul] using
        pow_le_pow_of_le_one (sub_nonneg.mpr y1) (by linarith : 1-y≤1) yes
    · simp only [event,if_neg yes,zero_mul]
      exact pow_nonneg (sub_nonneg.mpr y1) _
  have calc' := weighted_mono V hx x1 (fun J _ ↦ point J)
  rw [←event_layers]
  unfold weighted at calc' ⊢
  simp only [sum_mul,mul_assoc] at *
  exact calc'.trans (transform_bound V f hx x1 hy y1)

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.threshold_transform
