import ThetaPrefixCutoffJacobian

/-! Change of variables for either orientation of a finite even-CF cell. -/
noncomputable section
open Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixCellIntegral
open ThetaPrefixInterlacing

def inc (i : ℕ) (x : ℝ) : ℝ := (2*((i : ℝ)+1)-x)⁻¹
def dec (i : ℕ) (x : ℝ) : ℝ := (2*((i : ℝ)+1)+x)⁻¹

lemma inc_mem (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : inc i x ∈ Icc (0 : ℝ) 1 := by
  have h : 1 ≤ 2*((i : ℝ)+1)-x := by linarith [Nat.cast_nonneg (α := ℝ) i,hx.2]
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr h⟩

lemma dec_mem (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : dec i x ∈ Icc (0 : ℝ) 1 := by
  have h : 1 ≤ 2*((i : ℝ)+1)+x := by linarith [Nat.cast_nonneg (α := ℝ) i,hx.1]
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr h⟩

private lemma inc_deriv (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (inc i) ((inc i x)^2) x := by
  have h : 2*((i : ℝ)+1)-x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i,hx.2]
  have d := ((hasDerivAt_const x (2*((i : ℝ)+1))).sub (hasDerivAt_id x)).inv h
  simpa only [inc,zero_sub,neg_neg,one_div,inv_pow] using! d

private lemma dec_deriv (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (dec i) (-((dec i x)^2)) x := by
  have h : 2*((i : ℝ)+1)+x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i,hx.1]
  have d := ((hasDerivAt_const x (2*((i : ℝ)+1))).add (hasDerivAt_id x)).inv h
  simpa only [dec,zero_add,neg_div,one_div,inv_pow] using! d

theorem integral_inc (f : ℝ → ℝ) (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, left f i x) = ∫ x in inc i a..inc i b, f x := by
  have hc : ContinuousOn (inc i) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (inc_deriv i ⟨ha.trans hx.1,hx.2.trans hb⟩).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := inc i)
    (f' := fun x => (inc i x)^2) (g := f) hc _ (fun _ _ => sq_nonneg _)
  rw [min_eq_left hab,max_eq_right hab]
  exact fun x hx => inc_deriv i ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩

theorem integral_dec (f : ℝ → ℝ) (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, right f i x) = ∫ x in dec i b..dec i a, f x := by
  have hc : ContinuousOn (dec i) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (dec_deriv i ⟨ha.trans hx.1,hx.2.trans hb⟩).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (dec i) (-((dec i x)^2)) x := by
    rw [min_eq_left hab,max_eq_right hab]
    exact fun x hx => dec_deriv i ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := f) hc hd
    (fun _ _ => neg_nonpos.mpr (sq_nonneg _))
  change (∫ x in a..b, f (dec i x)*(dec i x)^2) = _
  simpa only [neg_neg,Function.comp_apply,mul_neg,intervalIntegral.integral_neg,intervalIntegral.integral_symm (a := dec i a) (b := dec i b)] using congrArg Neg.neg h

#print axioms integral_inc
#print axioms integral_dec

end Arxiv.«2501.03234».ThetaPrefixCellIntegral
