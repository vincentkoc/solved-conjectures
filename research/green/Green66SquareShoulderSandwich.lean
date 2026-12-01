import Mathlib

/-! If an approximate square lies just above a row remainder, every usable square is below its predecessor. -/

namespace Green66SquareShoulderSandwich

theorem predecessor {x δ E T ε : ℝ} {z : ℤ} {y : ℕ}
    (pos : 0<x) (t : T≤x) (eps : 0<ε) (small : 6*ε≤2)
    (error : |x-z|<δ) (width : δ≤ε) (shift : 2*x*δ≤E)
    (upper : E≤3*ε*x) (unit : 1≤ε*T) (fits : (y:ℝ)^2≤x^2-E) :
    (2-6*ε)*T ≤ x^2-E-(y:ℝ)^2 := by
  have near := abs_lt.mp error
  have under : x^2-E < (z:ℝ)^2 := by
    nlinarith only [shift,sq_nonneg (x-(z:ℝ)),
      mul_lt_mul_of_pos_left near.2 pos]
  have x1 : 1≤x := by
    by_contra! h
    have e1 : ε≤1 := by linarith
    nlinarith only [mul_lt_mul_of_pos_left h eps,mul_le_mul_of_nonneg_left t eps.le,unit,e1]
  have zp : 0<(z:ℝ) := by linarith only [x1,small,near.2,width]
  have ly : (y:ℝ)<z := by
    by_contra! hy
    have h := pow_le_pow_left₀ zp.le hy 2
    linarith only [h,fits,under]
  have lyZ : (y:ℤ)<z := by exact_mod_cast ly
  have y1 : (y:ℝ)+1≤z := by exact_mod_cast (show (y:ℤ)+1≤z by omega)
  have yx : (y:ℝ)≤x-(1-ε) := by linarith only [y1,near.1,width]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg y : (0:ℝ)≤y) yx 2
  have e1 : ε≤1 := by linarith
  have e2 : ε^2≤ε := by nlinarith only [mul_nonneg eps.le (sub_nonneg.mpr e1)]
  have move := mul_le_mul_of_nonneg_left t (show 0≤2-5*ε by linarith)
  nlinarith only [sq,upper,e2,eps.le,move,unit]

#print axioms Green66SquareShoulderSandwich.predecessor

end Green66SquareShoulderSandwich
