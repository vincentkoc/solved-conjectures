import Green51NearCoverCounts

/-! # Counting almost-tilings after scaling the sample weight -/

open scoped Pointwise

open Finset Real
namespace Green51NearTilingMenus
open scoped Classical Pointwise

noncomputable def near_factor (t y δ : ℝ) := (exp t-1+y)/(t*y^δ)

theorem scaled_exponential {a : ℕ} (ap : 0<a) {t : ℝ} (tp : 0<t) :
    (1+t/(a:ℝ))^a≤exp t := by
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  have step : 1+t/(a:ℝ)≤exp (t/(a:ℝ)) := by linarith only [add_one_le_exp (t/(a:ℝ))]
  calc
    _ ≤ (exp (t/(a:ℝ)))^a := pow_le_pow_left₀ (by positivity) step a
    _ = _ := by rw [←exp_nat_mul];congr 1;field_simp

theorem finite_cost {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (D : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (order : Fintype.card G=b*a)
    (shape : ∀ A∈D,A.card=a) (δ : ℝ) {t y : ℝ} (tp : 0<t) (yp : 0<y) (yu : y≤1) :
    ((near_menu D b δ).card:ℝ)≤D.card*(a:ℝ)^b*(near_factor t y δ)^b := by
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  have zpos := div_pos tp ar
  have ypow : y^(δ*(b:ℝ))=(y^δ)^b := by rw [←rpow_natCast,←rpow_mul yp.le]
  have h := finite_family D ap order shape δ zpos yp yu
  rw [ypow] at h
  have base : 0≤(1+t/(a:ℝ))^a-1+y := by linarith only [one_le_pow₀ (show (1:ℝ)≤1+t/a by linarith) (n:=a),yp]
  have bound : (1+t/(a:ℝ))^a-1+y≤exp t-1+y := by linarith only [scaled_exponential ap tp]
  have cap := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base bound _) (by positivity))
  have root : 0<t*y^δ := mul_pos tp (rpow_pos_of_pos yp _)
  have sharpen : ((near_menu D b δ).card:ℝ)*(t*y^δ)^b≤D.card*(exp t-1+y)^b*(a:ℝ)^b := by
    apply le_trans _ (mul_le_mul_of_nonneg_right cap (by positivity : 0≤(a:ℝ)^b))
    rw [mul_pow,div_pow]
    apply le_of_eq
    field_simp
  calc
    _ ≤ ((D.card:ℝ)*(exp t-1+y)^b*(a:ℝ)^b)/(t*y^δ)^b := (le_div_iff₀ (pow_pos root _)).mpr sharpen
    _ = _ := by unfold near_factor;rw [div_pow];ring

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.near_factor
#print axioms Green51NearTilingMenus.scaled_exponential
#print axioms Green51NearTilingMenus.finite_cost
