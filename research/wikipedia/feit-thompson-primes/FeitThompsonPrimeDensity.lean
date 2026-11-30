import FeitThompsonIndividualCertificates

/-! # Relative frequencies among primes, with inclusive cutoffs -/

open Finset Filter Real
open scoped Topology
namespace FeitThompsonPrimeConjecture.PrimeRows

private theorem prime_lower : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ 4*N.primeCounting*log N := by
  have top : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
    eventually_ge_atTop (2:ℕ)] with N slow hN
  have n2 : (2:ℝ)≤N := by exact_mod_cast hN
  have h := (div_le_iff₀ (log_pos (by linarith : (1:ℝ)<N))).mp (Chebyshev.pi_ge N)
  have s : log ((N:ℝ)+1) ≤ 1/8*((N:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1≤(N:ℝ)+1)),
      abs_of_nonneg (by positivity : (0:ℝ)≤N+1)] using slow
  have half : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [s,h,n2,mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α:=ℝ) N)]

theorem relative_zero (e : ℕ → ℕ) {C : ℝ} (cp : 0<C)
    (rate : ∀ᶠ N : ℕ in atTop, (e N:ℝ)*(log N)^2 ≤ C*N) :
    Tendsto (fun N : ℕ => (e (N+1):ℝ)/N.primeCounting) atTop (𝓝 0) := by
  have lim := (tendsto_const_nhds (x:=8*C)).div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) (g:=fun N : ℕ => 8*C/log N) _ lim
  filter_upwards [(tendsto_add_atTop_nat 1).eventually rate,prime_lower,
    Nat.tendsto_primeCounting.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ)] with N h lo πpos n2
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lg : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have pr : 0<(N.primeCounting:ℝ) := by exact_mod_cast πpos
  have hlog := log_le_log np (show (N:ℝ)≤(N+1:ℕ) by simp)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lg.le hlog 2)
    (Nat.cast_nonneg (α:=ℝ) (e (N+1)))
  have htwice : ((N+1:ℕ):ℝ)≤2*N := by exact_mod_cast (show N+1≤2*N by omega)
  have he := (hs.trans h).trans ((mul_le_mul_of_nonneg_left htwice cp.le).trans_eq (by ring : C*(2*N)=2*C*N))
  have finale := he.trans (mul_le_mul_of_nonneg_left lo (by positivity : 0≤2*C))
  apply (div_le_div_iff₀ pr lg).mpr
  apply le_of_mul_le_mul_right (a:=log (N:ℝ)) _ lg
  linarith only [finale]

theorem missed_prime_density {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Tendsto (fun N : ℕ => ((missed p r (N+1)).card:ℝ)/N.primeCounting) atTop (𝓝 0) := by
  obtain ⟨C,cp,h⟩ := root_certificate_count hp r
  exact relative_zero (fun N => (missed p r N).card) cp h

theorem original_prime_density {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => ((exceptional p (N+1)).card:ℝ)/N.primeCounting) atTop (𝓝 0) := by
  obtain ⟨C,cp,h⟩ := original_exception_count hp
  exact relative_zero (fun N => (exceptional p N).card) cp h

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.relative_zero
#print axioms FeitThompsonPrimeConjecture.PrimeRows.missed_prime_density
#print axioms FeitThompsonPrimeConjecture.PrimeRows.original_prime_density
