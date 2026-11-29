import Erdos722LogarithmicVarianceTilt
import Erdos722VanishingSupportError

/-! Compare the new relative error with the earlier square-root error uniformly in family size. -/
namespace Erdos722.BlockRefinements
open Finset Filter Topology Real
noncomputable section

theorem centered_error_uniform {q d a : ℕ} (hq : 0<q) (hd : 2≤d) (ha : 1≤a) (fit : a≤tiltRank d) :
    centeredError q d a≤16384*(d:ℝ)/q := by
  have md : d≤a*d := by simpa using Nat.mul_le_mul_right d ha
  have rank : a≤varianceRank d a := fit.trans ((Nat.sub_le _ _).trans (Nat.log_mono_right md))
  have hp : 0<(varianceRank d a:ℝ) := by exact_mod_cast variance_rank_pos ha hd
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have mult := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rank : (a:ℝ)≤varianceRank d a) (Nat.cast_nonneg (α:=ℝ) d)
  unfold centeredError
  rw [div_le_div_iff₀ (mul_pos hp qp) qp]
  have scaled := mul_le_mul_of_nonneg_right mult qp.le
  linarith only [scaled]

theorem centered_error_improvement {q d a : ℕ} (hq : 0<q) (hd : 2≤d) (ha : 1≤a) (fit : a≤tiltRank d) :
    centeredError q d a ≤ (512*sqrt ((d:ℝ)/q))*lowerError q d a := by
  have sub : (d:ℝ)≤(a:ℝ)*d := by exact_mod_cast (show d≤a*d by simpa using Nat.mul_le_mul_right d ha)
  have mono := sqrt_le_sqrt (div_le_div_of_nonneg_right sub (Nat.cast_nonneg (α:=ℝ) q))
  have sq := sq_sqrt (by positivity : 0≤(d:ℝ)/q)
  have mult := mul_le_mul_of_nonneg_left mono (sqrt_nonneg ((d:ℝ)/q))
  apply (centered_error_uniform hq hd ha fit).trans
  unfold lowerError
  calc _ = 16384*(sqrt ((d:ℝ)/q)*sqrt ((d:ℝ)/q)) := by rw [←pow_two,sq];ring
       _ ≤ 16384*(sqrt ((d:ℝ)/q)*sqrt ((a:ℝ)*d/q)) := mul_le_mul_of_nonneg_left mult (by norm_num)
       _ = _ := by ring

theorem centered_error_factor_tends :
    Tendsto (fun d : ℕ => 512*sqrt ((d:ℝ)/(4:ℝ)^d)) atTop (𝓝 0) := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<4)
  have d : Tendsto (fun d : ℕ => (d:ℝ)/(4:ℝ)^d) atTop (𝓝 0) := by simpa using lim
  simpa using (tendsto_const_nhds (x:=(512:ℝ))).mul d.sqrt

private theorem tower_above_linear {d : ℕ} (hd : 32≤d) : 32768*d≤4^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ];omega

theorem centered_error_half {d a : ℕ} (hd : 32≤d) (ha : 1≤a) (fit : a≤tiltRank d) :
    centeredError (4^d) d a≤1/2 := by
  have fast := tower_above_linear hd
  have qr : (0:ℝ)<(4^d:ℕ) := by positivity
  apply (centered_error_uniform (by positivity) (by omega) ha fit).trans
  apply (div_le_iff₀ qr).mpr
  have h : 32768*(d:ℝ)≤(4^d:ℕ) := by exact_mod_cast fast
  linarith only [h]

#print axioms centered_error_uniform
#print axioms centered_error_improvement
#print axioms centered_error_factor_tends
#print axioms centered_error_half
end
end Erdos722.BlockRefinements
