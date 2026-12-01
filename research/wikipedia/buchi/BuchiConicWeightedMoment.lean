import BuchiConicFourierMoment

/-! A weighted fourth moment for the spectrum of a translated conic. -/

set_option pp.fullNames true

open Finset
namespace Buchi.ConicWindow

theorem weighted_square {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * f i^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
  · exact fun i _ => hw i
  · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · intro i _
    nlinarith only [show (w i*f i)^2 = w i*(w i*f i^2) by ring]

theorem weighted_fourth {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : ℝ) (bound : ∀ i ∈ S, w i ≤ B) :
    (∑ i ∈ S, w i * f i)^4 ≤
      (∑ i ∈ S, w i)^3 * B * ∑ i ∈ S, f i^4 := by
  let W := ∑ i ∈ S, w i
  have hn : 0 ≤ W := sum_nonneg (fun i _ => hw i)
  have second := weighted_square S w f hw
  have fourth := weighted_square S w (fun i => f i^2) hw
  change _ ≤ W*_ at second fourth
  have mass : (∑ i ∈ S, w i * (f i^2)^2) ≤ B * ∑ i ∈ S, f i^4 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show (f i^2)^2 = f i^4 by ring]
    exact mul_le_mul_of_nonneg_right (bound i hi) (by positivity)
  calc
    _ = ((∑ i ∈ S, w i*f i)^2)^2 := by ring
    _ ≤ (W * ∑ i ∈ S, w i*f i^2)^2 := pow_le_pow_left₀ (sq_nonneg _) second 2
    _ = W^2 * (∑ i ∈ S, w i*(f i)^2)^2 := mul_pow _ _ _
    _ ≤ W^2 * (W * ∑ i ∈ S, w i*(f i^2)^2) := mul_le_mul_of_nonneg_left fourth (sq_nonneg _)
    _ ≤ W^2 * (W * (B * ∑ i ∈ S, f i^4)) := by gcongr
    _ = _ := by dsimp [W];ring

#print axioms Buchi.ConicWindow.weighted_square
#print axioms Buchi.ConicWindow.weighted_fourth

end Buchi.ConicWindow
