import Green66SquareShoulderSandwich
import FormalConjectures.GreensOpenProblems.«66»

/-! Uniform square gaps for all prescribed rows after a common downward shift. -/

namespace Green66ShiftedShoulderBounds
open Real

theorem row {D H W T j : ℝ} {z : ℤ} {y : ℕ}
    (d : 4≤D) (h : 1≤H) (w : 0<W) (scale : T=2*D*H*W)
    (j1 : 1≤j) (jh : j≤H^2) (room : j^2+1≤T/D)
    (approx : |T*sqrt j-z| < 1/(4*D*H))
    (fits : (y:ℝ)^2 ≤ T^2*j-4*j*W-j^2-1) :
    (2-6/D)*T ≤ T^2*j-4*j*W-j^2-1-(y:ℝ)^2 := by
  have d0 : 0<D := by linarith
  have h0 : 0<H := by linarith
  have t0 : 0<T := by rw [scale]; positivity
  have s1 : 1 ≤ sqrt j := by simpa using Real.sqrt_le_sqrt j1
  have sh : sqrt j ≤ H := (Real.sqrt_le_iff).mpr ⟨h0.le,jh⟩
  have sj := Real.sq_sqrt (by linarith : 0≤j)
  have tX : T ≤ T*sqrt j := by nlinarith only [mul_le_mul_of_nonneg_left s1 t0.le]
  have width : 1/(4*D*H) ≤ 1/D := by
    apply one_div_le_one_div_of_le d0
    nlinarith only [mul_le_mul_of_nonneg_left h d0.le,d0.le]
  have js : sqrt j ≤ j := by nlinarith only [sj,s1,mul_nonneg (sub_nonneg.mpr s1) (sqrt_nonneg j)]
  have shift : 2*(T*sqrt j)*(1/(4*D*H)) ≤ 4*j*W+j^2+1 := by
    have e : 2*(T*sqrt j)*(1/(4*D*H)) = W*sqrt j := by rw [scale]; field_simp; norm_num
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left js w.le,mul_nonneg w.le (by linarith : 0 ≤ j),sq_nonneg j]
  have term : 4*j*W ≤ (2/D)*(T*sqrt j) := by
    have e : (2/D)*(T*sqrt j) = 4*W*(H*sqrt j) := by rw [scale]; field_simp; ring
    rw [e]
    have a := mul_le_mul_of_nonneg_right sh (sqrt_nonneg j)
    rw [← pow_two,sj] at a
    nlinarith only [mul_le_mul_of_nonneg_left a w.le]
  have rem : 4*j*W+j^2+1 ≤ 3*(1/D)*(T*sqrt j) := by
    have l := div_le_div_of_nonneg_right tX d0.le
    simp only [div_eq_mul_inv,one_mul] at l room term ⊢
    nlinarith only [l,room,term]
  have sq : (T*sqrt j)^2 = T^2*j := by rw [mul_pow,sj]
  have fs : (y:ℝ)^2 ≤ (T*sqrt j)^2-(4*j*W+j^2+1) := by rw [sq]; linarith only [fits]
  have sm : 6*(1/D) ≤ 2 := by rw [← mul_div_assoc]; apply (div_le_iff₀ d0).mpr; linarith
  have unit : 1 ≤ (1/D)*T := by rw [div_eq_mul_inv] at room; rw [one_div]; nlinarith only [room,sq_nonneg j]
  have endpt := Green66SquareShoulderSandwich.predecessor (t0.trans_le tX) tX
    (one_div_pos.mpr d0) sm approx width shift rem unit fs
  rw [sq] at endpt
  simp only [div_eq_mul_inv,one_mul] at endpt ⊢
  linarith only [endpt]

#print axioms Green66ShiftedShoulderBounds.row
end Green66ShiftedShoulderBounds
