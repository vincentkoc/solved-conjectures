import Mathlib

/-! Explicit logarithmic thresholds for the finite exponential-moment bound. -/

namespace Green86DilationThresholds

open Filter Topology

def steps (L s : ℕ) : ℕ := (2*L)*s

theorem base {L : ℕ} (hL : 0 < L) (s : ℕ) :
    (2:ℝ)^s ≤ (1+1/(2*(L:ℝ)))^steps L s := by
  have pos : (0:ℝ)<2*L := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ)≤1/(2*L) by linarith [one_div_nonneg.mpr pos.le]) (2*L)
  have t : ((2*L:ℕ):ℝ)*(1/(2*(L:ℝ)))=1 := by push_cast; field_simp
  rw [t] at h
  unfold steps
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

theorem log_step (n : ℕ) : 2*(n:ℝ)<(2:ℝ)^(Nat.log 2 n+2) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have a : (n:ℝ)<(2:ℝ)^(Nat.log 2 n+1) := by exact_mod_cast h
  rw [show Nat.log 2 n+2=Nat.log 2 n+1+1 by omega,pow_succ]
  linarith

theorem eventually_power (L : ℕ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, (2*steps L (Nat.log 2 n+2):ℕ) ≤ (n:ℝ)^c := by
  have little := (isLittleO_log_rpow_atTop hc).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have grow := (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (little.def (show (0:ℝ) < 1/(16*(L+1:ℝ)) by positivity))
  filter_upwards [hlim, grow.eventually_ge_atTop (16*((L:ℝ)+1)), eventually_ge_atTop 1] with n hl hg hn
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have logtwo : (1/2:ℝ) ≤ Real.log 2 := by norm_num1; linarith [Real.log_two_gt_d9]
  have p := Nat.pow_log_le_self 2 (show n≠0 by omega)
  have p' : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast p
  have ln := Real.log_le_log (by positivity) p'
  rw [Real.log_pow] at ln
  change ‖Real.log (n:ℝ)‖ ≤ _*‖(n:ℝ)^c‖ at hl
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn)),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg npos.le c)] at hl
  change 16*((L:ℝ)+1) ≤ (n:ℝ)^c at hg
  have b : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
    nlinarith only [ln,mul_nonneg (Nat.cast_nonneg (Nat.log 2 n) : (0:ℝ)≤Nat.log 2 n)
      (sub_nonneg.mpr logtwo)]
  unfold steps
  push_cast
  have pp : (0:ℝ)<16*(L+1:ℝ) := by positivity
  have mass := (le_div_iff₀ pp).mp (show Real.log n ≤ (n:ℝ)^c/(16*(L+1:ℝ)) by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hl)
  nlinarith only [mass,hg,mul_nonneg (show (0:ℝ)≤4*L by positivity) (sub_nonneg.mpr b),
    Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]

end Green86DilationThresholds

#print axioms Green86DilationThresholds.steps
#print axioms Green86DilationThresholds.base
#print axioms Green86DilationThresholds.log_step
#print axioms Green86DilationThresholds.eventually_power
