import Mathlib

/-! Uniform estimates for the logarithmic curvature of an affine sieve factor,
including the integrable singularity immediately above the chain length. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real

theorem log_loss {x : ℝ} (_lo : 0≤x) (hi : x≤1/2) :
    |log (1-x)+x|≤2*x^2 := by
  have pos : 0<1-x := by linarith
  have above := log_le_sub_one_of_pos pos
  have below := one_sub_inv_le_log_of_pos pos
  have cap : (1-x)⁻¹≤1+x+2*x^2 := (inv_le_iff_one_le_mul₀ pos).mpr (by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1-2*x by linarith)])
  rw [abs_le];constructor <;> nlinarith [sq_nonneg x]

theorem tail_linearization {k v p : ℝ} (one : 1≤k) (hv : 0≤v) (le : v≤k)
    (big : 2*k≤p) :
    |(-k*log (1-1/p)+log (1-v/p))-(k-v)/p|≤4*(k/p)^2 := by
  have pp : 0<p := by linarith
  have loss := log_loss (show 0≤1/p by positivity) ((div_le_iff₀ pp).mpr (by linarith) : 1/p≤1/2)
  have error := log_loss (div_nonneg hv pp.le) ((div_le_iff₀ pp).mpr (by linarith) : v/p≤1/2)
  have hk := mul_le_mul_of_nonneg_left loss (by linarith : 0≤k)
  have sq := sq_le_sq₀ (by positivity : 0≤v/p) (by positivity : 0≤k/p)
  have cmp : v/p≤k/p := div_le_div_of_nonneg_right le pp.le
  have aa := abs_sub (log (1-v/p)+v/p) (k*(log (1-1/p)+1/p))
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤k)] at aa
  rw [show -k*log (1-1/p)+log (1-v/p)-(k-v)/p=
    (log (1-v/p)+v/p)-k*(log (1-1/p)+1/p) by ring]
  apply aa.trans
  have kk : k*(1/p)^2≤(k/p)^2 := by
    have hh := mul_le_mul_of_nonneg_right (show k≤k^2 by nlinarith [mul_nonneg (by linarith : 0≤k) (by linarith : 0≤k-1)]) (sq_nonneg (1/p))
    convert! hh using 1
    ring
  nlinarith [sq.mpr cmp]

theorem reciprocal_sqrt_sum (h : ℕ) :
    (∑ j∈range h,(Real.sqrt ((j:ℝ)+1))⁻¹) ≤ 2*Real.sqrt h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have p : 0<Real.sqrt ((h:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have b := Real.sqrt_le_sqrt (by linarith : (h:ℝ)≤h+1)
    have one := Real.sq_sqrt (by positivity : 0≤(h:ℝ)+1)
    have zero := Real.sq_sqrt (by positivity : 0≤(h:ℝ))
    have step : (Real.sqrt ((h:ℝ)+1))⁻¹≤2*(Real.sqrt ((h:ℝ)+1)-Real.sqrt h) := by
      rw [inv_le_iff_one_le_mul₀ p]
      nlinarith [sq_nonneg (Real.sqrt ((h:ℝ)+1)-Real.sqrt h)]
    linarith

#print axioms tail_linearization
#print axioms reciprocal_sqrt_sum
end CunninghamChain.SeriesDeficit
