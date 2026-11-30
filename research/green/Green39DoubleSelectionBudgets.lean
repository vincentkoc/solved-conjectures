import Mathlib

/-! # Integer probe sizes for short positive-sum descriptions -/

open Real
namespace Green39DoubleSelectionBudgets

noncomputable def fibre (z : ℝ) := ⌈5*exp (z/2)*z^2⌉₊
noncomputable def probe (z : ℝ) := ⌊exp (z/2)/(20*z^2)⌋₊
noncomputable def short (z : ℝ) := ⌈200*exp (z/2)*z^4⌉₊

theorem bounds {z : ℝ} (zz : 1≤z) (large : 40*z^2≤exp (z/2)) :
    20*z*(exp z*z)^2 < (fibre z:ℝ)^2*exp z ∧
    2*(fibre z:ℝ)*(probe z:ℝ) ≤ exp z ∧ (probe z:ℝ) ≤ exp z ∧
    4*z+(probe z:ℝ)*(4*z) < (short z:ℝ)/2 ∧
    4*z*(exp z*z) < (probe z:ℝ)*(short z:ℝ) ∧
    (short z:ℝ) ≤ 201*exp (z/2)*z^4 := by
  let y := exp (z/2)
  have yp : 0<y := exp_pos _
  have zp := zero_lt_one.trans_le zz
  have yo : 1≤y := one_le_exp (by positivity)
  have yz : 1 ≤ y*z^2 := one_le_mul_of_one_le_of_one_le yo (one_le_pow₀ zz)
  have ez : exp z=y*y := by dsimp only [y];rw [←exp_add];congr 1;ring
  have ML : 5*y*z^2 ≤ fibre z := Nat.le_ceil _
  have MS : (fibre z:ℝ) ≤ 6*y*z^2 := by
    have h : (fibre z:ℝ)<5*y*z^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,yz]
  have PS : (probe z:ℝ)*(20*z^2) ≤ y :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0≤y/(20*z^2)))
  have PL : y ≤ (probe z:ℝ)*(40*z^2) := by
    have h := (div_lt_iff₀ (by positivity : 0<20*z^2)).mp (Nat.lt_floor_add_one (y/(20*z^2)))
    change y < ((probe z:ℝ)+1)*(20*z^2) at h
    change 40*z^2 ≤ y at large
    linarith only [h,large]
  have SL : 200*y*z^4 ≤ short z := Nat.le_ceil _
  have S1 : 1≤y*z^4 := one_le_mul_of_one_le_of_one_le yo (one_le_pow₀ zz)
  have SS : (short z:ℝ) ≤ 201*y*z^4 := by
    have h : (short z:ℝ)<200*y*z^4+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [S1,h]
  rw [ez]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (short z:ℝ) ≤ 201*y*z^4
  refine ⟨?_,?_,?_,?_,?_,SS⟩
  · have h := pow_le_pow_left₀ (by positivity : 0≤5*y*z^2) ML 2
    have pos : 0 < y^4*z^3 := by positivity
    have cmp : z^3 ≤ z^4 := by nlinarith only [mul_le_mul_of_nonneg_left zz (pow_nonneg zp.le 3)]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y),mul_le_mul_of_nonneg_left cmp (pow_nonneg yp.le 4),pos]
  · nlinarith only [mul_le_mul_of_nonneg_right MS (show 0≤(probe z:ℝ) by positivity),
      mul_le_mul_of_nonneg_right PS yp.le,mul_nonneg (mul_nonneg yp.le (sq_nonneg z)) (show 0≤(probe z:ℝ) by positivity)]
  · have h₁ : (probe z:ℝ) ≤ y := by
      nlinarith only [PS,mul_le_mul_of_nonneg_left (one_le_pow₀ zz (n:=2)) (show 0≤(probe z:ℝ) by positivity),show 0≤(probe z:ℝ) by positivity]
    exact h₁.trans (le_mul_of_one_le_right yp.le yo)
  · have z3 : z≤z^4 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ zz (n:=3)) zp.le]
    have y3 : y≤y*z^4 := le_mul_of_one_le_right yp.le (one_le_pow₀ zz)
    have zy : z≤y*z^4 := z3.trans (le_mul_of_one_le_left (pow_nonneg zp.le _) yo)
    have z2 : z ≤ z^2 := by nlinarith only [mul_le_mul_of_nonneg_left zz zp.le]
    nlinarith only [PS,SL,y3,zy,S1,mul_le_mul_of_nonneg_left z2 (show 0≤(probe z:ℝ) by positivity)]
  · have p := mul_le_mul_of_nonneg_right PL (show 0≤5*y*z^2 by positivity)
    have h := mul_le_mul_of_nonneg_left SL (show 0≤(probe z:ℝ) by positivity)
    nlinarith only [p,h,mul_pos (sq_pos_of_pos yp) (sq_pos_of_pos zp)]

#print axioms bounds

end Green39DoubleSelectionBudgets
