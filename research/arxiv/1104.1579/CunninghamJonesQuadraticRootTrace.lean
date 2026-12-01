import Mathlib

/-! A complex square close to a negative real controls its real trace. -/
namespace CunninghamChain.JonesQuadraticTrace

theorem square_error (w : ℂ) (c : ℝ) :
    c*(2*w.re)^2  ≤  ‖w^2+(c:ℂ)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero]
  nlinarith only [sq_nonneg (w.re*w.re+w.im*w.im-c)]

theorem force_trace {w E : ℂ} {m r D L : ℝ} {T : ℤ}
    (nonnegative : 0 ≤ m) (scale : 0 < D) (radius : 1 ≤ r)
    (height : r^26 ≤ 2*m) (error : ‖E‖ ≤ L*r^12)
    (residual : E=w^2+((D^2*m:ℝ):ℂ))
    (exactTrace : (T:ℝ)=2*w.re) (large : 2*L^2 < D^2*r^2) : T=0 := by
  by_contra ne
  have ht : 1 ≤ (T:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ T^2 by have pos := sq_pos_of_ne_zero ne; omega)
  have sq := square_error w (D^2*m)
  rw [←residual,←exactTrace] at sq
  have err2 : ‖E‖^2 ≤ (L*r^12)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) error 2
  have dm : D^2*m ≤ D^2*m*(T:ℝ)^2 :=
    le_mul_of_one_le_right (by positivity) ht
  have bound := dm.trans (sq.trans err2)
  have pos : 0 < r^24 := by positivity
  have bad := mul_lt_mul_of_pos_right large pos
  have h := mul_le_mul_of_nonneg_left height (sq_nonneg D)
  nlinarith only [bad,h,bound]

#print axioms force_trace
end CunninghamChain.JonesQuadraticTrace
