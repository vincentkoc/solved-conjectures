import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # One-sided thresholds for logarithmic count deviations -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Real

noncomputable def logGap (s z : ℝ) := log (1+z)-log (max 1 s)

theorem log_reference {s : ℝ} (hs : 0< s) : log (max 1 s)=max 0 (log s) := by
  rcases le_total 1 s with h|h
  · rw [max_eq_right h,max_eq_right (log_nonneg h)]
  · rw [max_eq_left h,log_one,max_eq_left (log_nonpos hs.le h)]

theorem high_count {s z t : ℝ} (hz : 0≤ z) (ht : log 2≤ t) (h : t≤ logGap s z) :
    exp t*max 1 s≤2*z := by
  have base : 0< max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have tw : 2≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<2)] using exp_le_exp.mpr ht
  have e := exp_le_exp.mpr (show t+log (max 1 s)≤ log (1+z) by unfold logGap at h;linarith)
  rw [exp_add,exp_log base,exp_log (by linarith)] at e
  have lower : 2≤ exp t*max 1 s := (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_right tw base.le)
  linarith

theorem low_count {s z t : ℝ} (hz : 0≤ z) (ht : log 2≤ t) (h : logGap s z≤-t) :
    exp t≤ s ∧ z≤ s/2 := by
  have base : 0< max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have tw : 2≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<2)] using exp_le_exp.mpr ht
  have e := exp_le_exp.mpr (show t+log (1+z)≤ log (max 1 s) by unfold logGap at h;linarith)
  rw [exp_add,exp_log base,exp_log (by linarith)] at e
  have small : exp t≤ max 1 s := (le_mul_of_one_le_right (exp_pos t).le (by linarith : 1≤1+z)).trans e
  have gt : 1< s := by by_contra! hn;rw [max_eq_left hn] at small;linarith
  rw [max_eq_right gt.le] at e small
  exact ⟨small,by nlinarith [mul_nonneg (by linarith : 0≤ exp t-2) (show 0≤1+z by linarith)]⟩

theorem deviation_split {s z t : ℝ} (hz : 0≤ z) (ht : log 2≤ t) (h : t≤|logGap s z|) :
    exp t*max 1 s≤2*z ∨ (exp t≤ s ∧ z≤ s/2) := by
  rcases le_abs.mp h with h|h
  · exact Or.inl (high_count hz ht h)
  · exact Or.inr (low_count hz ht (by linarith))

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.log_reference
#print axioms Green51FlatMultiplicityLaw.high_count
#print axioms Green51FlatMultiplicityLaw.low_count
#print axioms Green51FlatMultiplicityLaw.deviation_split
