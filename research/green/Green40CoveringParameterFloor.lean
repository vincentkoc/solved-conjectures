import Green40CoveringRadiusEnvelope

/-! # A uniform lower bound on Shapiro's two-parameter upper certificate

This estimates the value of the proof's upper-bound expression. The
minimum density of covering codes can lie below that expression.
-/

open Green40ShapiroCoveringBound Green40CoveringRadiusEnvelope Real

namespace Green40CoveringParameterFloor

private theorem elementary_bound {R : ℕ} (hr : 0<R) {x y : ℝ} (hy : 1<y)
    (con : exp (-x)*y^R<1) :
    log y+R*(log y/(y-1)) ≤ bound R x y/R := by
  have rp : 0<(R:ℝ) := by exact_mod_cast hr
  have yp := zero_lt_one.trans hy
  have lp := log_pos hy
  have profit : (R:ℝ)*log y < x := by
    have h : exp (-x+R*log y)<exp 0 := by simpa [exp_add,exp_nat_mul,exp_log yp] using con
    linarith [exp_lt_exp.mp h]
  have xp := (mul_pos rp lp).trans profit
  have ym := sub_pos.mpr hy
  have ypos := pow_pos yp R
  have dp : 0<1-exp (-x)*y^R := sub_pos.mpr con
  have z : y/(y-1)=1+1/(y-1) := by field_simp [ym.ne']; ring
  have bern : 1+(R:ℝ)*(1/(y-1)) ≤ (y/(y-1))^R := by
    rw [z]
    have pos : 0 ≤ (1:ℝ)/(y-1) := by positivity
    exact one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1/(y-1)) R
  apply (le_div_iff₀ rp).mpr
  calc
    _ = ((R:ℝ)*log y)*(1+(R:ℝ)*(1/(y-1))) := by ring
    _ ≤ x*(y/(y-1))^R := mul_le_mul profit.le bern (by positivity) (by linarith [mul_pos rp lp])
    _ ≤ bound R x y := by
      apply (le_div_iff₀ dp).mpr
      apply mul_le_of_le_one_right (mul_nonneg xp.le (pow_nonneg (div_nonneg yp.le ym.le) R))
      linarith [mul_pos (exp_pos (-x)) ypos]

theorem parameter_floor {R : ℕ} (hr : 1<R) {x y : ℝ} (hy : 1<y)
    (con : exp (-x)*y^R<1) (positive : 0<leading R+1)
    (gap : leading R+1 ≤ 2*(log R-log (leading R+1))) :
    (R:ℝ)*(leading R+1) ≤ bound R x y := by
  let r : ℝ := R
  let T := leading r+1
  have r1 : 1<r := by dsimp [r]; exact_mod_cast hr
  have rp := zero_lt_one.trans r1
  have yp := zero_lt_one.trans hy
  have lp := log_pos hy
  have lr := log_pos r1
  have tp : 0<T := positive
  have floor : T ≤ log y+r*(log y/(y-1)) := by
    by_cases high : r ≤ y
    · let a := r*log r
      have ap : 0<a := mul_pos rp lr
      have z := log_le_sub_one_of_pos (div_pos ap yp)
      rw [log_div ap.ne' yp.ne'] at z
      have loga : log a=leading r := log_mul rp.ne' lr.ne'
      have zle : a/y ≤ r*(log y/(y-1)) := by
        calc
          a/y = r*(log r/y) := by dsimp [a]; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ rp.le
            exact (div_le_div_of_nonneg_right (log_le_log rp high) yp.le).trans
              (div_le_div_of_nonneg_left lp.le (sub_pos.mpr hy) (by linarith))
      dsimp [T]
      linarith
    · by_cases large : r/T ≤ y
      · have hlog := log_le_log (div_pos rp tp) large
        rw [log_div rp.ne' tp.ne'] at hlog
        have hy' : y-1≤r := by linarith
        have grow : log y ≤ r*(log y/(y-1)) := by
          rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hy)]
          nlinarith [mul_le_mul_of_nonneg_right hy' lp.le]
        change T ≤ 2*(log r-log T) at gap
        linarith
      · have yt : y*T < r := (lt_div_iff₀ tp).mp (lt_of_not_ge large)
        have z := one_sub_inv_le_log_of_pos yp
        have low : 1/y ≤ log y/(y-1) := by
          apply (le_div_iff₀ (sub_pos.mpr hy)).mpr
          calc
            _ = 1-y⁻¹ := by field_simp
            _ ≤ _ := z
        have := mul_le_mul_of_nonneg_left low rp.le
        have tr : T<r/y := (lt_div_iff₀ yp).mpr (by linarith)
        rw [div_eq_mul_one_div r y] at tr
        linarith
  have all := floor.trans (elementary_bound (by omega : 0<R) hy con)
  exact (mul_comm _ _).le.trans ((le_div_iff₀ rp).mp all)

#print axioms parameter_floor

end Green40CoveringParameterFloor
