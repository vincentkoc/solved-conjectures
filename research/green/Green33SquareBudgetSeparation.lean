import Mathlib

/-! Numerical separation for the weighted incidence inequality.
The constant is chosen to keep every loss explicit. -/
namespace Green33QuadraticDeficit

theorem square_budget_impossible (k d A E W:ℝ) (d1:1≤d) (kp:0<k)
    (large:10^10*d^2≤k) (an:0≤A) (mass:A≤5*k*d) (energy:k^2-10*k*d^2≤E)
    (charge:E-2*A≤W)
    (inc:W^2≤(k+3*d^2)*((31/32)*k*E+2*A^2+d*k*A)) : False := by
  have dp:0≤d:=by linarith only [d1]
  have ds:d≤d^2:=by nlinarith only [mul_nonneg dp (sub_nonneg.mpr d1)]
  have scale:=mul_le_mul_of_nonneg_left large kp.le
  have kd:=mul_le_mul_of_nonneg_left ds kp.le
  have floor:(999/1000)*k^2≤E:=by linarith only [scale,energy,sq_nonneg k]
  have ep:0<E:=by nlinarith only [floor,sq_pos_of_pos kp]
  have aLow:(999/1000)*E≤W:=by linarith only [mass,charge,scale,kd,floor,sq_nonneg k]
  have aPos:0≤(999/1000)*E:=by positivity
  have wl:=mul_le_mul aLow aLow aPos (aPos.trans aLow)
  have am:=mul_le_mul mass mass an (an.trans mass)
  have ak:=mul_le_mul_of_nonneg_left mass (mul_nonneg dp kp.le)
  have rest:2*A^2+d*k*A≤55*k^2*d^2:=by nlinarith only [am,ak]
  have sf:=mul_le_mul_of_nonneg_left floor kp.le
  have sk:=mul_le_mul_of_nonneg_left large (sq_nonneg k)
  have lim:55*k^2*d^2≤(1/1000)*k*E:=by nlinarith only [sf,sk,pow_nonneg kp.le 3]
  have fact:k+3*d^2≤(1001/1000)*k:=by linarith only [large,sq_nonneg d,kp]
  have core:(31/32)*k*E+2*A^2+d*k*A≤(97/100)*k*E:=by
    linarith only [rest,lim,mul_nonneg kp.le ep.le]
  have roof:=mul_le_mul fact core (by positivity) (by positivity)
  have floorE:=mul_le_mul_of_nonneg_right floor ep.le
  nlinarith only [inc,roof,wl,floorE,mul_pos (sq_pos_of_pos kp) ep]

#print axioms square_budget_impossible
end Green33QuadraticDeficit
