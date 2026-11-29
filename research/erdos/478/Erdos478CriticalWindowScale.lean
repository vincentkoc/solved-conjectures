import Erdos478IntegralMeanCalibration

/-! The critical span and a physical box width of one-fifth power. -/
namespace Erdos478.MaximalWindows
open Real Filter Topology
noncomputable section

def scale (x : ℝ) := (x/log x)^(2/5:ℝ)
def radius (x : ℝ) := (x/log x)^(1/5:ℝ)/2

theorem ratio_grows : Tendsto (fun X : ℕ => (X:ℝ)/log X) atTop atTop := by
  have small : Tendsto (fun X : ℕ => log X/(X:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have pos : ∀ᶠ X : ℕ in atTop,0<log X/(X:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with X hx
    have x : (1:ℝ)<X := by exact_mod_cast hx
    exact div_pos (log_pos x) (by linarith)
  have inv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨small,pos⟩)
  simpa only [Function.comp_def,inv_div] using inv

theorem scale_grows : Tendsto (fun X : ℕ => scale X) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0<(2/5:ℝ))).comp ratio_grows

theorem radius_grows : Tendsto (fun X : ℕ => radius X) atTop atTop := by
  apply Tendsto.atTop_div_const (by norm_num : (0:ℝ)<2)
  exact (tendsto_rpow_atTop (by norm_num : 0<(1/5:ℝ))).comp ratio_grows

theorem radius_square {x : ℝ} (hx : 1<x) : (radius x)^2=scale x/4 := by
  have pos := div_nonneg (by linarith : 0≤x) (log_pos hx).le
  rw [radius,scale,div_pow,←rpow_mul_natCast pos]
  norm_num

theorem radius_usable {X B : ℕ} (large : 3≤X) (bound : B≤X) :
    (radius X)^5*log (2*(B:ℝ)+1)≤X := by
  have x : (3:ℝ)≤X := by exact_mod_cast large
  have xx : 1<(X:ℝ) := by linarith
  have L := log_pos xx
  have sub : (B:ℝ)≤X := Nat.cast_le.mpr bound
  have arg : 2*(B:ℝ)+1≤(X:ℝ)^2 := by nlinarith only [sub,x,sq_nonneg ((X:ℝ)-2)]
  have le := log_le_log (by positivity : 0<2*(B:ℝ)+1) arg
  rw [log_pow] at le
  have base : 0<(X:ℝ)/log X := div_pos (by linarith) L
  rw [radius,div_pow,←rpow_mul_natCast base.le]
  norm_num
  have h := mul_le_mul_of_nonneg_left le base.le
  have eq : ((X:ℝ)/log X)*log X=X := div_mul_cancel₀ _ L.ne'
  linarith only [h,eq,x]

theorem scale_at_large_prime {X p : ℕ} (hx : 2≤X) (px : p≤X) (big : sqrt (X:ℝ)≤p) :
    scale p≤2*scale X := by
  have x : (1:ℝ)<X := by exact_mod_cast hx
  have xp : 0<(X:ℝ) := by linarith
  have lp := log_pos x
  have logp := log_le_log (sqrt_pos.mpr xp) big
  rw [log_sqrt xp.le] at logp
  have pp : 0<log (p:ℝ) := by linarith
  have major : (p:ℝ)/log p≤2*((X:ℝ)/log X) := by
    rw [←mul_div_assoc,div_le_div_iff₀ pp lp]
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr px : (p:ℝ)≤X) lp.le
    have b := mul_le_mul_of_nonneg_left logp xp.le
    linarith only [a,b]
  have small : (2:ℝ)^(2/5:ℝ)≤2 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (2/5:ℝ)≤1)
  have xm := div_nonneg xp.le lp.le
  have result := rpow_le_rpow (div_nonneg (Nat.cast_nonneg p) pp.le) major (by norm_num : (0:ℝ)≤2/5)
  rw [mul_rpow (by norm_num) xm] at result
  exact result.trans (mul_le_mul_of_nonneg_right small (rpow_nonneg xm _))

#print axioms scale
#print axioms radius
#print axioms ratio_grows
#print axioms scale_grows
#print axioms radius_grows
#print axioms radius_square
#print axioms radius_usable
#print axioms scale_at_large_prime
end
end Erdos478.MaximalWindows