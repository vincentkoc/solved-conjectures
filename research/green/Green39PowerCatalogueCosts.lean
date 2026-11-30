import Green39PowerSliceSizes
import Green39DoubleCatalogueCosts

/-! # Comparing the two-list entropy with the Newman exponent at unequal sizes -/

open Real Green39PowerSliceSizes

namespace Green39PowerCatalogueCosts

theorem budget_fit {θ d : ℝ} {N : ℕ} (g : Sizes θ N) (dp : 0<d) (cut : d≤1/4) :
    (budget θ d N:ℝ) ≤ count (1-θ) N*log (count (1-θ) N) := by
  let y := (N:ℝ)^(1-θ)
  let z := log (N:ℝ)
  let h := count (1-θ) N
  have nn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by have := g.order;omega)
  have yp : 0≤y := rpow_nonneg (by positivity) _
  have zp : 0≤z := log_nonneg nn
  have floor : (budget θ d N:ℝ) ≤ d*y*z := Nat.floor_le (mul_nonneg (mul_nonneg dp.le yp) zp)
  have lg : z/3 ≤ log (h:ℝ) := by have hh := g.lower_log;change z≤3*log (h:ℝ) at hh;linarith only [hh]
  have large := mul_le_mul g.rounded lg (div_nonneg zp (by norm_num)) (show 0≤(h:ℝ) by positivity)
  change 3/4*y*(z/3) ≤ (h:ℝ)*log h at large
  nlinarith only [floor,large,mul_le_mul_of_nonneg_right cut (mul_nonneg yp zp)]

theorem saved {u v R z : ℝ} (uz : 0≤u*z) (rp : 0<R) (zz : 1≤z)
    (dom : (4002+R)*z^6 ≤ exp ((v-u)*z)) :
    4000*exp (u*z)*z^5+2*z-exp (v*z)/z ≤ -R*z := by
  have zp := zero_lt_one.trans_le zz
  have split : exp (v*z)=exp (u*z)*exp ((v-u)*z) := by rw [←exp_add];congr 1;ring
  have cover : (4002+R)*exp (u*z)*z^5 ≤ exp (v*z)/z := by
    apply (le_div_iff₀ zp).mpr
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_left dom (exp_pos (u*z)).le]
  have power : z ≤ z^5 := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ zz (n:=4)) zp.le]
  have factor : z ≤ exp (u*z)*z^5 := power.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_exp uz) (pow_nonneg zp.le 5))
  nlinarith only [cover,mul_le_mul_of_nonneg_left factor (show 0≤2+R by positivity)]

#print axioms budget_fit
#print axioms saved

end Green39PowerCatalogueCosts
