import LychrelDigitLengthBound

/-! Logarithmic stopping-time thresholds measured in decimal digits. -/
namespace LychrelNumbers.NineRuns
open Filter Real
open scoped Topology

noncomputable def horizon (c : ℝ) (d : ℕ) : ℕ := ⌊c*log d⌋₊

private theorem power_cost {c : ℝ} (hc : 0≤c) {d : ℕ} (hd : 1≤d) :
    (10:ℝ)^(2*horizon c d+6) ≤ 10^6*(d:ℝ)^(2*c*log 10) := by
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have pos : (0:ℝ)<d := by linarith
  have ht : (horizon c d : ℝ) ≤ c*log d := Nat.floor_le (mul_nonneg hc (log_nonneg one))
  have l := log_pos (show (1:ℝ)<10 by norm_num)
  have up : (10:ℝ)^(2*horizon c d) ≤ (d:ℝ)^(2*c*log 10) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10),
      Real.rpow_def_of_pos pos,exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ht l.le]
  rw [pow_add,mul_comm (_^_) ((10:ℝ)^6)]
  gcongr

private theorem span_cost {c e : ℝ} (hc : 0≤c) (he : 0<e) :
    ∀ᶠ d : ℕ in atTop, ((4*horizon c d+6 : ℕ):ℝ) ≤ (d:ℝ)^e/(2*10^6) := by
  have K : 0 < (4*c+6)*(2*10^6) := by positivity
  have little := (isLittleO_log_rpow_atTop he).bound (inv_pos.mpr K)
  have castUp : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logUp := Real.tendsto_log_atTop.comp castUp
  filter_upwards [castUp.eventually little, logUp.eventually_ge_atTop 1, eventually_ge_atTop 1] with d small big hd
  change 1 ≤ log (d:ℝ) at big
  change ‖log (d:ℝ)‖ ≤ _ * ‖(d:ℝ)^e‖ at small
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg d) e)] at small
  have ht : (horizon c d:ℝ) ≤ c*log d := Nat.floor_le (mul_nonneg hc (by linarith))
  have scaled := (le_div_iff₀ K).mp (show log (d:ℝ) ≤ (d:ℝ)^e/((4*c+6)*(2*10^6)) by
    simpa [div_eq_mul_inv,mul_comm] using small)
  push_cast
  apply (le_div_iff₀ (by norm_num)).mpr
  nlinarith

theorem stretched_exception {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (gap : 2*c*log 10+g<1) :
    ∀ᶠ d : ℕ in atTop, ((earlyStarts (horizon c d) d).card:ℝ)/10^d ≤ exp (-(d:ℝ)^g) := by
  let a := 2*c*log 10
  let e := 1-(a+g)
  have ep : 0<e := by dsimp [e,a]; linarith
  have grow := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop hc
  filter_upwards [span_cost hc.le ep,grow.eventually_ge_atTop 1,eventually_ge_atTop 1] with d small big hd
  let T := horizon c d
  let J := 4*T+6
  let B := d/J
  have ht : 0<T := Nat.floor_pos.mpr big
  have dp : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have one : (1:ℝ)≤d := by exact_mod_cast hd
  have dg := Real.one_le_rpow one hg.le
  have denpos : (0:ℝ)<10^(2*T+6) := by positivity
  have denone : (1:ℝ)≤10^(2*T+6) := one_le_pow₀ (by norm_num)
  have expid : (d:ℝ)^e * (d:ℝ)^a * (d:ℝ)^g = d := by
    rw [← Real.rpow_add dp,← Real.rpow_add dp,show e+a+g=1 by dsimp [e]; ring,Real.rpow_one]
  change (J:ℝ) ≤ (d:ℝ)^e/(2*10^6) at small
  have den : (10:ℝ)^(2*T+6) ≤ 10^6*(d:ℝ)^a := power_cost hc.le hd
  have budget : (J:ℝ)*10^(2*T+6)*(d:ℝ)^g ≤ (d:ℝ)/2 := calc
    _ ≤ ((d:ℝ)^e/(2*10^6))*(10^6*(d:ℝ)^a)*(d:ℝ)^g := by gcongr
    _ = ((d:ℝ)^e*(d:ℝ)^a*(d:ℝ)^g)/2 := by ring
    _ = _ := by rw [expid]
  have jp : 0<J := by dsimp [J]; omega
  have last : d < (B+1)*J := (Nat.div_lt_iff_lt_mul jp).mp (Nat.lt_succ_self B)
  have last' : (d:ℝ)<((B:ℝ)+1)*J := by exact_mod_cast last
  have Jp : (0:ℝ)<J := by exact_mod_cast jp
  have prodone := one_le_mul_of_one_le_of_one_le denone dg
  have bound : (d:ℝ)^g ≤ (B:ℝ)/10^(2*T+6) := by
    apply (le_div_iff₀ denpos).mpr
    by_contra! bad
    have h := mul_lt_mul_of_pos_right bad Jp
    have h' := mul_le_mul_of_nonneg_right prodone Jp.le
    nlinarith
  exact (finite_exception ht d).trans (exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg bound))

#print axioms LychrelNumbers.NineRuns.stretched_exception
end LychrelNumbers.NineRuns
