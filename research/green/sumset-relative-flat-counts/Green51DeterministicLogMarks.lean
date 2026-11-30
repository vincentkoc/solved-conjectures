import Green51SubcriticalFlatPrecision
import Green51RankCutoffCalibration

/-! # Logarithmic errors when a flat count is close to its positive mean -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Real Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw
open scoped Classical

theorem log_box {v η : ℝ} (ep : 0<η) (tiny : η≤1/4) (lo : 1-η< v) (hi : v<1+2*η) :
    |log v|≤2*η := by
  have vp : 0< v := by linarith
  have a := log_le_sub_one_of_pos vp
  have b := log_le_sub_one_of_pos (inv_pos.mpr vp)
  rw [log_inv] at b
  have invb : v⁻¹≤1+2*η := by
    rw [inv_eq_one_div,div_le_iff₀ vp]
    have m := mul_le_mul_of_nonneg_left lo.le (by linarith : 0≤1+2*η)
    nlinarith [mul_nonneg ep.le (show 0≤1-2*η by linarith)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

noncomputable def markedGap (z : ℕ) (s c : ℝ) :=
  log (1+(z:ℝ))-log (max 1 s)-(if 0< z then log c else 0)

theorem early_log_error {s c η : ℝ} (ep : 0<η) (tiny : η≤1/4) (cp : 1≤ c) (sl : 1/η≤ s)
    (z : ℕ) (accurate : |(z:ℝ)/(c*s)-1|<η) : |markedGap z s c|≤2*η := by
  have cp' : 0< c := lt_of_lt_of_le zero_lt_one cp
  have one : 1≤ s := (show 1≤1/η from (le_div_iff₀ ep).mpr (by linarith)).trans sl
  have sp : 0< s := lt_of_lt_of_le zero_lt_one one
  have m : 0< c*s := mul_pos cp' sp
  have zp : 0< z := by
    by_contra! h
    have zz : z=0 := by omega
    simp only [zz,Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_one] at accurate
    linarith
  have invb : 1/(c*s)≤η := by
    rw [div_le_iff₀ m]
    have h := (div_le_iff₀ ep).mp sl
    have cs : s≤ c*s := le_mul_of_one_le_left sp.le cp
    nlinarith only [h,mul_le_mul_of_nonneg_left cs ep.le]
  let v := (1+(z:ℝ))/(c*s)
  have bounds := abs_lt.mp accurate
  have id : v=1/(c*s)+(z:ℝ)/(c*s) := add_div ..
  have h := log_box ep tiny (v:=v) (by
    rw [id];linarith [bounds.1,show 0<1/(c*s) by positivity])
    (by rw [id];linarith [bounds.2])
  have pos : 0<1+(z:ℝ) := by positivity
  rw [markedGap,max_eq_right one,if_pos zp]
  convert h using 2
  rw [show v=(1+(z:ℝ))/(c*s) by rfl,log_div pos.ne' m.ne',log_mul cp'.ne' sp.ne']
  ring

theorem late_log_error {s c : ℝ} (small : s≤1) : markedGap 0 s c=0 := by
  simp [markedGap,max_eq_left small]

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.log_box
#print axioms Green51AffineCountConcentration.early_log_error
#print axioms Green51AffineCountConcentration.late_log_error
