import FormalConjectures.Wikipedia.Hall

/-! Exact integer rounding for the Hall gap near a square. -/
namespace Hall.NearSquareGaps

theorem original_type (C e : ℝ) : HallIneq C e ↔
    ∀ x y : ℤ, y^2 ≠ x^3 → |y^2-x^3| > C*(|x| : ℝ)^e := Iff.rfl

def numerator (a b : ℤ) : ℤ := 8*a^4+12*a^2*b+3*b^2

theorem rounded_identity (a b y : ℤ) :
    (8*a*|y|-numerator a b)*(8*a*|y|+numerator a b) =
      64*a^2*(y^2-(a^2+b)^3)-b^3*(8*a^2+9*b) := by
  have h : |y|^2=y^2 := sq_abs y
  unfold numerator
  linear_combination 64*a^2*h

theorem extremal_gap (t : ℤ) :
    (216*t^6+36*t^3+1)^2-((6*t^2)^2+4*t)^3=8*t^3+1 := by ring

private theorem factor_zero {r s : ℤ} (hs : 0 < s) (h : |r*s| < s) : r=0 := by
  by_contra hn
  have hr : 1 ≤ |r| := by have := abs_pos.mpr hn; omega
  rw [abs_mul,abs_of_pos hs] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) hs.le]

theorem offset_le (a b : ℤ) (ha : 4 ≤ a) (hb : 100*|b|^3 ≤ a^2) : |b| ≤ a := by
  by_contra! h
  have cub := pow_lt_pow_left₀ h (by omega : 0 ≤ a) (by decide : 3 ≠ 0)
  nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ a-1 by omega), pow_nonneg (abs_nonneg b) 3]

theorem small_gap_forces (a b y : ℤ) (ha : 4 ≤ a) (hb : 100*|b|^3 ≤ a^2)
    (hd : 100*|y^2-(a^2+b)^3| ≤ a^2) :
    8*a*|y|=numerator a b ∧
      64*a^2*(y^2-(a^2+b)^3)=b^3*(8*a^2+9*b) ∧ (4*a) ∣ 3*b^2 := by
  have ha0 : 0 ≤ a := by omega
  have ha2 : a ≤ a^2 := by nlinarith [mul_nonneg ha0 (show 0 ≤ a-1 by omega)]
  have hb1 := offset_le a b ha hb
  have lo : -a ≤ b := (abs_le.mp hb1).1
  have hi : b ≤ a := (abs_le.mp hb1).2
  have large : a^4 ≤ numerator a b := by
    unfold numerator
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ a+b by omega),
      mul_nonneg (pow_nonneg ha0 3) (show 0 ≤ a-4 by omega),sq_nonneg b]
  have absQ : |8*a^2+9*b| ≤ 17*a^2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have corr : 100*(|b|^3*|8*a^2+9*b|) ≤ 17*a^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg a),
      mul_nonneg (pow_nonneg (abs_nonneg b) 3) (sub_nonneg.mpr absQ)]
  have main : 100*(64*a^2*|y^2-(a^2+b)^3|) ≤ 64*a^4 := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hd)]
  have bound := abs_sub_le (64*a^2*(y^2-(a^2+b)^3)) 0 (b^3*(8*a^2+9*b))
  rw [sub_zero,zero_sub,abs_neg] at bound
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 64*a^2 by positivity),abs_mul,abs_pow] at bound
  have aux : 0 ≤ 8*a*|y| := by positivity
  have ap : 0 < a^4 := by positivity
  let r := 8*a*|y|-numerator a b
  let s := 8*a*|y|+numerator a b
  have hs : 0 < s := by dsimp [s]; omega
  have hr : r = 0 := by
    apply factor_zero hs
    change |(8*a*|y|-numerator a b)*(8*a*|y|+numerator a b)| < _
    rw [rounded_identity]
    dsimp [s]
    linarith
  change 8*a*|y|-numerator a b=0 at hr
  have id := rounded_identity a b y
  rw [hr,zero_mul] at id
  refine ⟨by omega,by omega,?_,?_⟩
  · exact 2*|y|-2*a^3-3*a*b
  · unfold numerator at hr
    linear_combination -hr

#print axioms Hall.NearSquareGaps.original_type
#print axioms Hall.NearSquareGaps.rounded_identity
#print axioms Hall.NearSquareGaps.extremal_gap
#print axioms Hall.NearSquareGaps.small_gap_forces
end Hall.NearSquareGaps
