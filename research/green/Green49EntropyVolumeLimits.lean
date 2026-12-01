import Green49BinomialModeBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # The entropy rate of binary Hamming-ball volumes -/

open Filter Real
open scoped Topology
namespace Green49EntropyVolumeLimits

open Green49BinomialModeBounds

theorem odds_cost {p : ℝ} (hp : 0 < p) (p1 : p < 1) :
    binEntropy p = log (1+p/(1-p)) - p*log (p/(1-p)) := by
  have nz : 1-p ≠ 0 := by linarith
  rw [show 1+p/(1-p) = (1-p)⁻¹ by field_simp; ring, log_inv, log_div hp.ne' nz]
  simp only [binEntropy, log_inv]
  ring

theorem volume_pos (n r : ℕ) : 0 < volume n r := by
  have h : n.choose 0 ≤ volume n r := Finset.single_le_sum (f := fun j => n.choose j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))
  rw [Nat.choose_zero_right] at h
  omega

/-- Finite entropy bounds lose at most the logarithm of the number of shells. -/
theorem finite_bounds {n r : ℕ} (rp : 0 < r) (fit : 2*r ≤ n) :
    (n:ℝ)*binEntropy ((r:ℝ)/n) - log ((n:ℝ)+1) ≤ log (volume n r) ∧
    log (volume n r) ≤ (n:ℝ)*binEntropy ((r:ℝ)/n) := by
  have hr : r<n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast rp.trans hr
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  let p := (r:ℝ)/n
  let z := (r:ℝ)/(n-r:ℕ)
  have pp : 0<p := div_pos rr np
  have pl : p<1 := (div_lt_one np).mpr (by exact_mod_cast hr)
  have pos : (0:ℝ)<(n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have zp : 0<z := div_pos rr pos
  have le : z≤1 := (div_le_one pos).mpr (by exact_mod_cast (show r≤n-r by omega))
  have odds : z=p/(1-p) := by
    dsimp [z,p]
    rw [Nat.cast_sub hr.le]
    field_simp
  have identity : (n:ℝ)*binEntropy p = n*log (1+z)-r*log z := by
    rw [odds_cost pp pl, ←odds, mul_sub, ←mul_assoc]
    congr 2
    dsimp [p]
    field_simp
  have vp : (0:ℝ)<volume n r := by exact_mod_cast volume_pos n r
  have top := log_le_log (pow_pos (by linarith : 0<1+z) n) (lower hr)
  have bot := log_le_log (mul_pos vp (pow_pos zp r)) (upper n r hr.le zp.le le)
  change log ((1+z)^n) ≤ log ((n+1:ℕ)*((volume n r:ℝ)*z^r)) at top
  rw [log_mul (by positivity : ((n+1:ℕ):ℝ)≠0) (mul_pos vp (pow_pos zp r)).ne',
    log_mul vp.ne' (pow_pos zp r).ne', log_pow, log_pow, Nat.cast_add_one] at top
  rw [log_mul vp.ne' (pow_pos zp r).ne', log_pow, log_pow] at bot
  change (n:ℝ)*binEntropy p - _ ≤ _ ∧ _ ≤ (n:ℝ)*binEntropy p
  rw [identity]
  constructor <;> linarith

/-- The logarithmic loss per coordinate vanishes. -/
theorem log_shell_loss : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have k : Tendsto (fun n : ℕ => log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (by simpa using k.add h)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    have le := log_le_log (by positivity : (0:ℝ)<n+1) (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [log_mul (by norm_num) np.ne'] at le
    simpa only [← add_div] using div_le_div_of_nonneg_right le np.le

/-- Arbitrary growing dimensions and radii with limiting density strictly between zero and one half. -/
theorem volume_rate (N R : ℕ → ℕ) {p : ℝ} (pp : 0<p) (ph : p<1/2)
    (grow : Tendsto N atTop atTop)
    (ratio : Tendsto (fun n => (R n:ℝ)/N n) atTop (𝓝 p)) :
    Tendsto (fun n => log (volume (N n) (R n))/(N n:ℝ)) atTop (𝓝 (binEntropy p)) := by
  have e := binEntropy_continuous.continuousAt.tendsto.comp ratio
  have loss := log_shell_loss.comp grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using e.sub loss) e
  all_goals
    filter_upwards [grow.eventually (eventually_gt_atTop 0), ratio.eventually (lt_mem_nhds pp),
      ratio.eventually (gt_mem_nhds ph)] with n hn hpos hhalf
    have np : (0:ℝ)<N n := by exact_mod_cast hn
    have pos : 0 < R n := by
      have := (div_pos_iff_of_pos_right np).mp hpos
      exact_mod_cast this
    have fit : 2*R n ≤ N n := by
      have := (div_lt_iff₀ np).mp hhalf
      have le : (2:ℝ)*R n ≤ N n := by linarith
      exact_mod_cast le
    have bounds := finite_bounds pos fit
    try dsimp [Function.comp_def]
    first
    | apply (le_div_iff₀ np).mpr
      field_simp [np.ne']
      linarith [bounds.1]
    | exact (div_le_iff₀ np).mpr (by linarith [bounds.2])

end Green49EntropyVolumeLimits

#print axioms Green49EntropyVolumeLimits.finite_bounds
#print axioms Green49EntropyVolumeLimits.volume_rate
