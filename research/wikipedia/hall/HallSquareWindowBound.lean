import HallSquareWindowRounding

/-! A sharp three-quarter-power Hall bound in a neighborhood of each square. -/
namespace Hall.NearSquareGaps

theorem squared_bound (a b y : ℤ) (ha : 4 ≤ a) (hb : 100*|b|^3 ≤ a^2)
    (hne : y^2 ≠ (a^2+b)^3) : a^3 ≤ 10000*(y^2-(a^2+b)^3)^2 := by
  let D := y^2-(a^2+b)^3
  change a^3 ≤ 10000*D^2
  have ha0 : 0 ≤ a := by omega
  have ha2 : 0 < a^2 := by positivity
  by_cases hd : 100*|D| ≤ a^2
  · obtain ⟨_,eq,dv⟩ := small_gap_forces a b y ha hb hd
    change 64*a^2*D=b^3*(8*a^2+9*b) at eq
    have hn : b ≠ 0 := by
      rintro rfl
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] at eq
      have hD : D ≠ 0 := sub_ne_zero.mpr hne
      exact (mul_ne_zero (by positivity) hD) eq
    have hdiv := Int.le_of_dvd (show 0 < 3*b^2 by positivity) dv
    have ha3 : a ≤ |b|^2 := by rw [sq_abs]; omega
    have blo := (abs_le.mp (offset_le a b ha hb)).1
    have hQ : 4*a^2 ≤ 8*a^2+9*b := by
      nlinarith [mul_nonneg ha0 (show 0 ≤ a-4 by omega)]
    have absEq := congrArg abs eq
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 64*a^2 by positivity),abs_mul,abs_pow,
      abs_of_nonneg (show 0 ≤ 8*a^2+9*b by linarith)] at absEq
    have cube : |b|^3 ≤ 16*|D| := by
      by_contra! h
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg b) 3) (sub_nonneg.mpr hQ),
        mul_pos ha2 (sub_pos.mpr h)]
    have lower := pow_le_pow_left₀ ha0 ha3 3
    have upper := pow_le_pow_left₀ (pow_nonneg (abs_nonneg b) 3) cube 2
    rw [mul_pow,sq_abs] at upper
    nlinarith [sq_nonneg D]
  · have h := pow_le_pow_left₀ (sq_nonneg a) (by omega : a^2 ≤ 100*|D|) 2
    rw [mul_pow,sq_abs] at h
    nlinarith [mul_nonneg (pow_nonneg ha0 3) (show 0 ≤ a-1 by omega)]

theorem quarter_power_window (a x y : ℤ) (ha : 4 ≤ a) (hw : 100*|x-a^2|^3 ≤ a^2)
    (hne : y^2 ≠ x^3) : (|x| : ℝ)^(3/4 : ℝ) ≤ 200*(|y^2-x^3| : ℝ) := by
  let b := x-a^2
  have hx : x=a^2+b := by dsimp [b]; ring
  have hsq := squared_bound a b y ha hw (hx ▸ hne)
  rw [← hx] at hsq
  have size := offset_le a b ha hw
  have ab : a ≤ a^2 := by nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)]
  have ax : |x| ≤ 2*a^2 := by
    rw [hx]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg a)]
    omega
  have left := pow_le_pow_left₀ (abs_nonneg x) ax 3
  have right := pow_le_pow_left₀ (show 0 ≤ a^3 by positivity) hsq 2
  have quart : |x|^3 ≤ (200*|y^2-x^3|)^4 := by
    rw [mul_pow,show |y^2-x^3|^4=(y^2-x^3)^4 by
      rw [show 4=2*2 by decide, pow_mul, sq_abs, ← pow_mul]]
    nlinarith [pow_nonneg (sq_nonneg (y^2-x^3)) 2]
  have hR : (|x| : ℝ)^3 ≤ (200*(|y^2-x^3| : ℝ))^4 := by exact_mod_cast quart
  have absx : 0 ≤ (|x| : ℝ) := by positivity
  have H := Real.rpow_le_rpow (pow_nonneg absx 3) hR (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast,← Real.rpow_mul absx] at H
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)] at H
  norm_num at H ⊢
  exact H

#print axioms Hall.NearSquareGaps.squared_bound
#print axioms Hall.NearSquareGaps.quarter_power_window
end Hall.NearSquareGaps
