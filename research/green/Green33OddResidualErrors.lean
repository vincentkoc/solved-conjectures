import Green33OddResidualCertificate

/-! Absolute errors in the trimmed mass and in the common pair budget. -/
namespace Green33OddResidual
open Green33AsymmetricGap

noncomputable abbrev tolerance : ℝ := 1/10^12
noncomputable abbrev margin : ℝ := 1/10^13

/-- At k=x¹² and L comparable to x, the discarded terms are O(x¹¹u) in mass
and O(x¹¹) in the pair budget. -/
theorem clean_bounds {k g u M L h D V P F Y x : ℝ} (b : Bounds k g u M)
    (a : Data k g u M L h D V P F Y) (two : 2≤u) (upper : g≤(2+margin)*k)
    (huge : 10^18≤x) (size : x^12=k) (low : x≤L-2) (high : L≤6*x) :
    (1-tolerance)*k*u≤P ∧ D^2+V≤(2+tolerance)*k ∧ g+u+2≤(2+tolerance)*k := by
  have xo : 1≤x := by linarith
  have xn := zero_le_one.trans xo
  have kn : 2≤k := two.trans b.labels
  have up : 0<u := by linarith
  have coarse : g≤3*k := upper.trans (mul_le_mul_of_nonneg_right (by norm_num [margin]) (by linarith))
  have ul : u≤18*x^10 := by
    have z := Real.rpow_le_rpow (show 0≤(g+k)/2+1 by linarith [b.budget])
      (show (g+k)/2+1≤3*k by linarith) (by norm_num : 0≤(5:ℝ)/6)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at z
    have powk : k^((5:ℝ)/6)=x^10 := by
      rw [←size,←Real.rpow_natCast_mul xn];norm_num
    rw [powk] at z
    have th := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤3) (by norm_num : (5:ℝ)/6≤1)
    nlinarith only [b.reflected,z,mul_le_mul_of_nonneg_right th (by positivity : 0≤x^10),one_le_pow₀ (n:=10) xo]
  have ml : M≤4*x^6 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [b.localized,b.labels,b.d_size,coarse,kn,size]
  have factor : k≤(4*M+14)*u := by
    apply le_of_mul_le_mul_right (a:=u) _ up
    nlinarith only [b.core,coarse,mul_nonneg (sub_nonneg.mpr two) (by linarith : 0≤k),one_le_pow₀ (n:=2) b.positive]
  have cut : g+2≤(12*M+44)*u := by nlinarith only [coarse,factor,two]
  have p6 : x^6≤x^11 := pow_le_pow_right₀ xo (by decide)
  have p8 : x^8≤x^11 := pow_le_pow_right₀ xo (by decide)
  have p10 : x^10≤x^11 := pow_le_pow_right₀ xo (by decide)
  have p1 : 1≤x^11 := one_le_pow₀ xo
  have hu := mul_le_mul (show 5+2*L≤17*x by linarith) ul up.le (by positivity : 0≤17*x)
  have zz := mul_le_mul (sq_le_sq' (by linarith : -(6*x)≤L) high) ml b.d_nonneg (sq_nonneg _)
  have coeff : 12*M+44+(5+2*L)*u+2*L^2*M≤800*x^11 := by
    nlinarith only [hu,zz,ml,p6,p8,p1]
  have dec : 400*x^11≤tolerance*k := by
    rw [←size];dsimp [tolerance]
    nlinarith only [mul_le_mul_of_nonneg_right huge (by positivity : 0≤x^11),p1]
  have ph : h≤5*x^11 := by
    apply le_of_mul_le_mul_left (a:=x) _ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right low a.hn,a.high,coarse,b.labels,kn,size]
  have err : 40*x^11≤(tolerance-margin)*k := by
    rw [←size];dsimp [tolerance,margin]
    nlinarith only [mul_le_mul_of_nonneg_right huge (by positivity : 0≤x^11),p1]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [a.lower,cut,mul_le_mul_of_nonneg_right coeff up.le,mul_le_mul_of_nonneg_right dec up.le]
  · nlinarith only [a.joint,a.dm,ml,ul,ph,p1,p6,p10,upper,err]
  · nlinarith only [ul,p1,p10,upper,err]

#print axioms clean_bounds
end Green33OddResidual
