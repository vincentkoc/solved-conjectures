import Mathlib.Tactic

/-! The basis surplus and the translate surplus enter the energy bound with
different exponents. All estimates below are finite. -/

namespace Green33ComplementEnergy

private theorem energy_case {b c r g k t : ℝ} (bp : 0 < b) (cp : 0 < c) (rp : 0 < r)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (cb : c ≤ b) (lower : b ≤ 4*t*r)
    (many : c*r ≤ 3*g) (energy : g^4 ≤ k*c^5*(2*b^2+r*t*b)) :
    b ≤ 46656*k*t^4 := by
  have f := pow_le_pow_left₀ (mul_nonneg cp.le rp.le) many 4
  have r4 : r^4 ≤ 81*k*c*(2*b^2+r*t*b) := by
    apply le_of_mul_le_mul_left (a := c^4) _ (pow_pos cp _)
    nlinarith only [f,energy]
  have r3 : r^3 ≤ 729*k*b^2*t := by
    apply le_of_mul_le_mul_right (a := r) _ rp
    have col : 81*k*c*(2*b^2+r*t*b) ≤ 81*k*b*(2*b^2+r*t*b) := by gcongr
    have sup := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ k*b^2)
    nlinarith only [r4,col,sup]
  have cubed := pow_le_pow_left₀ bp.le lower 3
  apply le_of_mul_le_mul_right (a := b^2) _ (pow_pos bp _)
  nlinarith only [cubed,mul_le_mul_of_nonneg_left r3 (pow_nonneg ht 3)]

private theorem translate_case {b c r e m t u : ℝ} (bp : 0 < b)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (ht : 0 ≤ t) (hu : 1 ≤ u)
    (one : 1 ≤ b) (mc : m ≤ b) (mixed : e ≤ u*b) (overlap : m^2 ≤ m+2*e)
    (lower : b ≤ 4*t*r) (cwide : b ≤ 4*c) (many : c*r ≤ 3*m*e) :
    b ≤ 13824*t^2*u^3 := by
  have up : 0 ≤ u := zero_le_one.trans hu
  have small : (m+1)^2 ≤ 6*u*b := by
    nlinarith only [overlap,mixed,mc,one,mul_le_mul_of_nonneg_right hu bp.le]
  have rc : r ≤ 12*u*(m+1) := by
    apply le_of_mul_le_mul_right (a := b) _ bp
    nlinarith only [mul_le_mul_of_nonneg_right cwide hr,many,
      mul_le_mul_of_nonneg_left mixed hm,mul_nonneg up bp.le]
  have red : b ≤ 48*t*u*(m+1) := by
    nlinarith only [lower,mul_le_mul_of_nonneg_left rc ht]
  have square := pow_le_pow_left₀ bp.le red 2
  apply le_of_mul_le_mul_right (a := b) _ bp
  nlinarith only [square,mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ t^2*u^2)]

theorem separated_budget {b c n r e m g k t u : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hm : 0 ≤ m) (hr : 1 ≤ r)
    (hk : 0 ≤ k) (ht : 1 ≤ t) (hu : 1 ≤ u) (mc : m ≤ c)
    (count : b*c=n+e) (order : 2*n ≤ b^2+2)
    (basisCost : b^2+b-2*n ≤ t*b) (mixed : e ≤ u*b)
    (maximal : (b-1)*(b-2) ≤ (r-1)*(b^2+b-2*n))
    (overlap : m^2 ≤ m+2*e)
    (energy : g^4 ≤ k*c^5*(2*b^2+r*(b^2+b-2*n)))
    (row : c*(2*c+r) ≤ b*c+m*e+g+2*c) :
    b ≤ 65536*max ((k+1)*t^4) (t^2*u^3) := by
  let K := max ((k+1)*t^4) (t^2*u^3)
  have kt : (k+1)*t^4 ≤ K := le_max_left ..
  have ku : t^2*u^3 ≤ K := le_max_right ..
  have t0 : 0 ≤ t := zero_le_one.trans ht
  have u0 : 0 ≤ u := zero_le_one.trans hu
  have r0 : 0 ≤ r := zero_le_one.trans hr
  have t4 : t^4 ≤ K := (le_mul_of_one_le_left (pow_nonneg t0 _) (by linarith)).trans kt
  have t2 : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have t1 : t ≤ t^2 := by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr ht)]
  have u3 : u ≤ u^3 := by simpa only [pow_one] using pow_le_pow_right₀ hu (show 1 ≤ 3 by decide)
  have ub : u ≤ K :=
    u3.trans ((le_mul_of_one_le_left (pow_nonneg u0 _) (one_le_pow₀ ht)).trans ku)
  by_contra! neg
  change 65536*K < b at neg
  have four : 4 ≤ b := by linarith
  have bp : 0 < b := by linarith
  have cb : c ≤ b := by
    apply le_of_mul_le_mul_left (a:=2*b) _ (by positivity)
    have high : 2*u+2 ≤ b := by linarith
    nlinarith only [count,order,mixed,mul_nonneg hb (sub_nonneg.mpr high),four]
  have bl : b ≤ 2*c+t := by
    apply le_of_mul_le_mul_left (a:=b) _ bp
    nlinarith only [basisCost,count,he,hb]
  have cwide : b ≤ 4*c := by linarith
  have lower : b ≤ 4*t*r := by
    apply le_of_mul_le_mul_right (a:=b) _ bp
    have cap := mul_le_mul_of_nonneg_left basisCost (sub_nonneg.mpr hr)
    nlinarith only [maximal,cap,mul_nonneg t0 hb,
      mul_nonneg (by linarith : 0 ≤ b-4) (by linarith : 0 ≤ b-2),four]
  have split : c*r ≤ c*(t+2)+m*e+g := by
    nlinarith only [row,mul_le_mul_of_nonneg_left bl hc]
  by_cases first : c*r ≤ 3*(c*(t+2))
  · have rp : r ≤ 3*(t+2) := by
      apply le_of_mul_le_mul_left (a:=c) _ (by linarith)
      linarith only [first]
    nlinarith only [lower,mul_le_mul_of_nonneg_left rp t0,neg,t1,t2,t4]
  by_cases second : c*r ≤ 3*m*e
  · have z := translate_case bp r0 hm t0 hu (by linarith) (mc.trans cb) mixed overlap
      lower cwide second
    nlinarith only [z,ku,neg,mul_nonneg (sq_nonneg t) (pow_nonneg u0 3)]
  have last : c*r ≤ 3*g := by linarith only [first,second,split]
  have energy' : g^4 ≤ k*c^5*(2*b^2+r*t*b) := by
    apply energy.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left basisCost r0]
  have z := energy_case bp (by linarith) (by linarith) hk t0 cb lower last energy'
  nlinarith only [z,kt,neg,pow_nonneg t0 4,mul_nonneg hk (pow_nonneg t0 4)]

#print axioms separated_budget

end Green33ComplementEnergy
