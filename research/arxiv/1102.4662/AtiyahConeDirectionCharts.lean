import FormalConjectures.Arxiv.«1102.4662».AtiyahSutcliffe

/-! Estimates in the two affine charts of the actual direction lift. -/

namespace AtiyahSutcliffe.Cone

noncomputable def horizontal (v : Point) : ℂ := (v 0 : ℂ) + (v 1 : ℂ)*Complex.I

private theorem horizontal_identity (v : Point) :
    ‖horizontal v‖^2 + (v 2)^2 = ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [horizontal, Fin.sum_univ_three, sq]

private theorem vertical_le (v : Point) : |v 2| ≤ ‖v‖ := by
  have h := horizontal_identity v
  nlinarith [sq_abs (v 2), norm_nonneg v, abs_nonneg (v 2), sq_nonneg ‖horizontal v‖]

theorem forward_chart (v : Point) {δ : ℝ} (hd : 0 ≤ δ) (hv : 0 < v 2)
    (hs : ‖horizontal v‖ ≤ 2*δ*v 2) :
    (directionLift v).1 ≠ 0 ∧ ‖(directionLift v).2‖ ≤ δ*‖(directionLift v).1‖ := by
  have vz := vertical_le v
  rw [abs_of_pos hv] at vz
  by_cases pole : ‖v‖-v 2=0
  · simp [directionLift, pole, hd]
  have dp : 0 < ‖v‖-v 2 := lt_of_le_of_ne (sub_nonneg.mpr vz) (Ne.symm pole)
  have sp : 0 < ‖v‖+v 2 := by linarith
  have id : (‖v‖-v 2)*(‖v‖+v 2)=‖horizontal v‖^2 := by nlinarith [horizontal_identity v]
  have hn : 0 < ‖horizontal v‖ := by
    by_contra! hn
    have hz := le_antisymm hn (norm_nonneg _)
    rw [hz] at id
    nlinarith [mul_pos dp sp]
  have hsmall : ‖horizontal v‖ ≤ δ*(‖v‖+v 2) := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr vz)]
  have hden : ‖v‖-v 2 ≤ δ*‖horizontal v‖ := by
    apply le_of_mul_le_mul_right (a := ‖v‖+v 2) _ sp
    rw [id, mul_right_comm]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hn.le]
  change (if ‖v‖-v 2=0 then (1,0) else (horizontal v / ((‖v‖-v 2:ℝ):ℂ),1) : ℂ × ℂ).1 ≠ 0 ∧ _
  simp only [directionLift, if_neg pole]
  refine ⟨div_ne_zero (norm_pos_iff.mp hn) (by exact_mod_cast pole), ?_⟩
  change ‖(1:ℂ)‖ ≤ δ * ‖horizontal v / ((‖v‖-v 2:ℝ):ℂ)‖
  rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp, ← mul_div_assoc,
    le_div_iff₀ dp, one_mul]
  exact hden

theorem backward_chart (v : Point) {δ : ℝ} (hd : 0 ≤ δ) (hv : v 2 < 0)
    (hs : ‖horizontal v‖ ≤ 2*δ*(-v 2)) :
    (directionLift v).2 ≠ 0 ∧ ‖(directionLift v).1‖ ≤ δ*‖(directionLift v).2‖ := by
  have vz := vertical_le v
  rw [abs_of_neg hv] at vz
  have dp : 0 < ‖v‖-v 2 := by linarith [norm_nonneg v]
  simp only [directionLift, if_neg dp.ne', norm_one, mul_one]
  refine ⟨one_ne_zero, ?_⟩
  change ‖horizontal v / ((‖v‖-v 2:ℝ):ℂ)‖ ≤ δ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp, div_le_iff₀ dp]
  nlinarith [mul_nonneg hd (show 0 ≤ ‖v‖+v 2 by linarith)]

#print axioms AtiyahSutcliffe.Cone.forward_chart
#print axioms AtiyahSutcliffe.Cone.backward_chart

end AtiyahSutcliffe.Cone
