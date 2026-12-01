import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Set

namespace Erdos478.FiberLogSurvival

/-- Log probability of selecting at most one element of a fiber of size `m+1`. -/
noncomputable def logFactor (m x : ℝ) : ℝ := m * Real.log (1 - x) + Real.log (1 + m * x)

theorem factor_slope (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (logFactor m) (-(m * (m + 1) * x) / ((1 - x) * (1 + m * x))) x := by
  have hu : 0 < 1 + m * x := by positivity
  have hl : 0 < 1 - x := by linarith
  have d₁ := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hl.ne').const_mul m
  have d₂ := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul m)).log hu.ne'
  convert d₁.add d₂ using 1 <;> first | rfl | (simp only [Pi.sub_apply, Pi.add_apply, id_eq]; field_simp; ring)

theorem compare_from_zero {f g f' g' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (df : ∀ x ∈ Icc 0 u, HasDerivAt f (f' x) x)
    (dg : ∀ x ∈ Icc 0 u, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc 0 u, f' x ≤ g' x) (h0 : f 0 ≤ g 0) : f u ≤ g u := by
  have d (x : ℝ) (hx : x ∈ Icc 0 u) := (dg x hx).sub (df x hx)
  have mono : MonotoneOn (fun x => g x - f x) (Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (fun x hx => (d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    exact fun x hx => sub_nonneg.mpr (h x (interior_subset hx))
  have hu' := mono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp at hu'
  linarith

theorem factor_lower (m u : ℝ) (hm : 0 ≤ m) (hu : 0 ≤ u) (h1 : u < 1) :
    m * (m + 1) * (Real.log (1 - u) + u) ≤ logFactor m u := by
  let q := m * (m + 1)
  apply compare_from_zero (f := fun x => q * (Real.log (1 - x) + x))
      (g := logFactor m) (f' := fun x => -(q * x) / (1 - x))
      (g' := fun x => -(q * x) / ((1 - x) * (1 + m * x))) hu
  · intro x hx
    have hl : 0 < 1 - x := by linarith [hx.2]
    have d := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hl.ne').add (hasDerivAt_id x)
    convert d.const_mul q using 1 <;> first | rfl | (simp only [Pi.sub_apply, id_eq]; field_simp; ring)
  · exact fun x hx => factor_slope m x hm hx.1 (hx.2.trans_lt h1)
  · intro x hx
    have hq : 0 ≤ q := mul_nonneg hm (by linarith)
    have hl : 0 < 1 - x := by linarith [hx.2]
    have hx0 := hx.1
    have hd : 1 - x ≤ (1 - x) * (1 + m * x) := by nlinarith [mul_nonneg hl.le (mul_nonneg hm hx0)]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg hq hx0) hl hd
  · simp [logFactor]

theorem factor_upper (m A u : ℝ) (hm : 0 ≤ m) (hA : 0 < A) (hmA : m ≤ A)
    (hu : 0 ≤ u) (h1 : u < 1) :
    logFactor m u ≤ m * (m + 1) / A ^ 2 * (Real.log (1 + A * u) - A * u) := by
  let q := m * (m + 1)
  apply compare_from_zero (f := logFactor m)
      (g := fun x => q / A ^ 2 * (Real.log (1 + A * x) - A * x))
      (f' := fun x => -(q * x) / ((1 - x) * (1 + m * x)))
      (g' := fun x => -(q * x) / (1 + A * x)) hu
  · exact fun x hx => factor_slope m x hm hx.1 (hx.2.trans_lt h1)
  · intro x hx
    have hx0 := hx.1
    have ha : 0 < 1 + A * x := by positivity
    have da := (hasDerivAt_id x).const_mul A
    have dd := (((hasDerivAt_const x (1 : ℝ)).add da).log ha.ne').sub da
    convert dd.const_mul (q / A ^ 2) using 1 <;> first | rfl | (simp only [Pi.add_apply, id_eq]; field_simp; ring)
  · intro x hx
    have hx0 := hx.1
    have hq : 0 ≤ q := mul_nonneg hm (by linarith)
    have hl : 0 < 1 - x := by linarith [hx.2]
    have hm' : 0 < 1 + m * x := by positivity
    have hd : (1 - x) * (1 + m * x) ≤ 1 + A * x := by
      nlinarith [mul_nonneg hx0 hm'.le, mul_le_mul_of_nonneg_right hmA hx0]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg hq hx0) (mul_pos hl hm') hd
  · simp [logFactor]

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.factor_lower
#print axioms Erdos478.FiberLogSurvival.factor_upper
