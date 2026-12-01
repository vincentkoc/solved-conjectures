import RationalDistanceEdgeHeight
import RationalDistanceEdgeContact

/-! Effective repulsion from an edge using the integer quartic height estimate. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

open scoped EuclideanGeometry

private theorem rescale (C w : ℝ) (i j : ℕ) :
    2*(C*(10*w^i)^j) = (2*C*10^j)*w^(i*j) := by
  rw [mul_pow,pow_mul]
  ac_rfl

theorem log_gap_bound {C : ℝ} (H : QuarticHeightEstimate C)
    {q x y a b z : ℤ} (hq : 0<q) (h : Bottom q x y a b) (hz : z^2=x^2+(q-y)^2) :
    Real.log (q:ℝ) ≤ (2*C*10^12800)*(max (a-x) (b-(q-x)):ℤ)^((76800:ℕ)) := by
  let k := a-x
  let l := b-(q-x)
  let K := max k l
  obtain ⟨hk,hl,_,_⟩ := gaps h
  change 0<k at hk
  change 0<l at hl
  have hkK : k≤K := le_max_left ..
  have hlK : l≤K := le_max_right ..
  have hpos : 0<K := hk.trans_le hkK
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := coefficient_bounds hk hl hkK hlK
  have hheight : 1≤10*K^6 := by
    have hh : 0<10*K^6 := by positivity
    omega
  have hp : 0<coeff₄ k l := by unfold coeff₄; positivity
  have he := (third_corner h hz).symm.trans (quartic_expansion k l y)
  have hy := H _ _ _ _ _ _ _ _ hp h.above hheight h₄ h₃ h₂ h₁ h₀
    (discriminant_ne_zero hk hl) he
  have hr : (q:ℝ)≤(y:ℝ)^2 := by exact_mod_cast (leg_bounds h).1
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  calc
    Real.log (q:ℝ) ≤ Real.log ((y:ℝ)^2) := Real.log_le_log hq' hr
    _ = 2*Real.log (y:ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 2*(C*((10*K^6:ℤ):ℝ)^12800) := mul_le_mul_of_nonneg_left hy (by norm_num)
    _ = _ := by
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      exact rescale C (K:ℝ) 6 12800

/-- The scaled distance to the nearer endpoint times a power of log q forces a larger height.
Only the three displayed vertex distances enter this transfer. -/
theorem original_log_repulsion (P : ℝ²) {C : ℝ} (hC : 0≤C) (H : QuarticHeightEstimate C)
    {q x y : ℤ} (hq : 0<q) (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hwest : 0≤x) (heast : x≤q) (habove : 0<y)
    (h₀ : ¬ Irrational (dist P (UnitSquareCorners 0)))
    (h₁ : ¬ Irrational (dist P (UnitSquareCorners 1)))
    (h₃ : ¬ Irrational (dist P (UnitSquareCorners 3))) :
    Real.log (q:ℝ)*(min x (q-x):ℤ)^((76800:ℕ)) ≤
      (2*C*10^12800)*((y:ℝ)^2)^((76800:ℕ)) := by
  obtain ⟨a,b,z,h,hz⟩ := original_grid P hx hy hwest heast habove h₀ h₁ h₃
  let K := max (a-x) (b-(q-x))
  let d := min x (q-x)
  have hd : 0≤d := le_min hwest (sub_nonneg.mpr heast)
  have hK : 0<K := lt_of_lt_of_le (gaps h).1 (le_max_left ..)
  have hscale : (K:ℝ)*(d:ℝ)≤(y:ℝ)^2 := by exact_mod_cast (leg_bounds h).2
  have hlog := log_gap_bound H hq h hz
  change Real.log (q:ℝ)*(d:ℝ)^76800 ≤ _
  calc
    _ ≤ ((2*C*10^12800)*(K:ℝ)^76800)*(d:ℝ)^76800 := by
      exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = (2*C*10^12800)*((K:ℝ)*(d:ℝ))^76800 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hscale _

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.log_gap_bound
#print axioms RationalDistanceProblem.Edge.original_log_repulsion
