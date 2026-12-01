import Erdos478FixedSamplePairMass

open Finset
open scoped Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds

section Relative
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem relative_sandwich (V : Finset α) (f : α → β) {h : ℕ} (positive : 0 < h) (fits : h ≤ V.card)
    {e : ℝ} (pe : 0 < e) (small : e ≤ 1) (room : (1+e)*((h : ℝ)/V.card) < 1) :
    bernoulliFree (V.image f) (excess V f) ((1+e)*((h : ℝ)/V.card)) - 2/(e^2*h) ≤ survival V f h ∧
    survival V f h ≤ bernoulliFree (V.image f) (excess V f) ((1-e)*((h : ℝ)/V.card)) + 2/(e^2*h) := by
  have pN : (0 : ℝ) < V.card := by exact_mod_cast positive.trans_le fits
  have ph : (0 : ℝ) < h := by exact_mod_cast positive
  let upperX := (1+e)*((h : ℝ)/V.card)
  let lowerX := (1-e)*((h : ℝ)/V.card)
  have pplus : 0 ≤ upperX := by dsimp [upperX];positivity
  have pminus : 0 ≤ lowerX := mul_nonneg (sub_nonneg.mpr small) (by positivity)
  have ordered : lowerX ≤ upperX := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have upperMean : (V.card : ℝ)*upperX = (1+e)*h := by dsimp [upperX];field_simp
  have lowerMean : (V.card : ℝ)*lowerX = (1-e)*h := by dsimp [lowerX];field_simp
  have cost (x : ℝ) (px : 0 ≤ x) (mx : (V.card : ℝ)*x ≤ 2*h) :
      (V.card : ℝ)*x*(1-x)/(e*h)^2 ≤ 2/(e^2*h) := by
    calc
      _ ≤ (2*(h:ℝ))/(e*h)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [mul_nonneg (mul_nonneg pN.le px) px]
      _ = _ := by field_simp
  constructor
  · have ell := fixed_lower V f fits pplus room (mul_pos pe ph) (by rw [upperMean];nlinarith)
    have c := cost upperX pplus (by rw [upperMean];nlinarith [mul_le_mul_of_nonneg_right small ph.le])
    linarith
  · have up := fixed_upper V f fits pminus (ordered.trans_lt room) (mul_pos pe ph)
      (by rw [lowerMean];nlinarith)
    have c := cost lowerX pminus (by rw [lowerMean];nlinarith [mul_nonneg pe.le ph.le])
    linarith

end Relative

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.relative_sandwich
