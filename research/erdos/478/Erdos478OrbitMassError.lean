import Erdos478OrbitLogCeiling
import Erdos478LogarithmicInversion
import Erdos478EvenGapDeficit

/-! The double logarithm of the finite prime ceiling, with an error vanishing per collision. -/
namespace Erdos478.ReflectedOrbit
open Real Filter EffectiveResolvent
noncomputable section

private theorem log_shift (x : ℝ) (hx : 0<x) : x*log (x+2)≤x*log x+2 := by
  have h := log_le_sub_one_of_pos (div_pos (show 0<x+2 by linarith) hx)
  rw [log_div (by linarith) hx.ne'] at h
  have prod := mul_le_mul_of_nonneg_left h hx.le
  have cancel : x*((x+2)/x-1)=2 := by field_simp; ring
  rw [cancel] at prod
  linarith

private theorem bound_log_terms (x : ℝ) (hx : 1≤x) :
    76*log (2*x+4)+2*(x+1)*(x+2)*log (x+2) ≤
      x*(x+1)*log (x*(x+1))+(x+1)*(80*log (6*x)+4) := by
  have xp : 0<x := by linarith
  have plus : 0≤x+1 := by linarith
  have shift := mul_le_mul_of_nonneg_left (log_shift x xp) plus
  have a := log_le_log (show 0<2*x+4 by linarith) (show 2*x+4≤6*x by linarith)
  have b := log_le_log (show 0<x+2 by linarith) (show x+2≤6*x by linarith)
  have c := log_le_log xp (show x≤x+1 by linarith)
  have length : 0≤log (6*x) := log_nonneg (by linarith)
  rw [log_mul xp.ne' (by linarith)]
  nlinarith only [shift,a,mul_le_mul_of_nonneg_left b plus,
    mul_le_mul_of_nonneg_left c (mul_nonneg xp.le plus),mul_nonneg xp.le length]

theorem orbit_log_cost {δ : ℝ} (hp : 0<δ) :
    ∀ᶠ n : ℕ in atTop,76*log (2*(n:ℝ)+4)+4*log (orbitDegree n) ≤ ((n:ℝ)*(n+1))*(log ((n:ℝ)*(n+1))+2*log 2-3+δ) := by
  have tail := log_affine_sublinear 80 (80*log 6+4) δ (by norm_num) hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually tail,eventually_ge_atTop 1] with n err hn
  have h : 1≤(n:ℝ) := by exact_mod_cast hn
  have pos : 0<(n:ℝ) := by linarith
  have extra : 80*log (6*(n:ℝ))+4≤δ*n := by
    rw [log_mul (by norm_num) pos.ne']
    linarith only [err]
  have alg := bound_log_terms (n:ℝ) h
  have o := log_orbit_upper n
  nlinarith only [alg,o,mul_le_mul_of_nonneg_left extra (show 0≤(n:ℝ)+1 by linarith)]

#print axioms orbit_log_cost
end
end Erdos478.ReflectedOrbit