import MinModulusCriticalSystems
import MinModulusRandomThreshold
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Normed

/-! At the composition scale every fixed polynomial in the dimension is negligible compared with the modulus. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Filter RandomValidity
open scoped Topology

theorem four_pow_bound {n : ℕ} (hn : 4 ≤ n) : (4:ℝ)^n ≤ 2*n*(scale n:ℝ) := by
  have h := (Nat.four_pow_lt_mul_centralBinom n hn).le
  rw [Nat.centralBinom_eq_two_mul_choose,←twice_scale (by omega)] at h
  exact_mod_cast (show 4^n ≤ 2*n*scale n by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h)

theorem polynomial_over_prime (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k/(p n).val) atTop (𝓝 0) := by
  have g := tendsto_pow_const_mul_const_pow_of_lt_one (k+1) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ)<1)
  have lim := (g.mul h).const_mul 2
  simp only [zero_mul,mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop 4] with n hn
  have pp : 0 < ((p n).val:ℝ) := by exact_mod_cast (p n).prop.pos
  have four := four_pow_bound hn
  have prod := mul_le_mul_of_nonneg_left four (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) k)
  change (n:ℝ)^k / (p n).val ≤ 2 * (((n:ℝ)^(k+1) * (1/4:ℝ)^n) * ((scale n:ℝ)/(p n).val))
  rw [one_div_pow,pow_succ]
  field_simp
  nlinarith only [four,prod]

theorem eventually_modulus (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (r : ℕ) :
    ∀ᶠ n in atTop, 2*n+r+4 < (p n).val := by
  have q := (polynomial_over_prime p h 1).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [q,eventually_ge_atTop (r+5)] with n hn hr
  have pp : 0 < ((p n).val:ℝ) := by exact_mod_cast (p n).prop.pos
  simp only [pow_one] at hn
  have field := (div_lt_iff₀ pp).mp hn
  have big : 4*n < (p n).val := by exact_mod_cast (show 4*(n:ℝ)<(p n).val by linarith)
  omega

#print axioms Arxiv.«2607.08366».CriticalProfiles.four_pow_bound
#print axioms Arxiv.«2607.08366».CriticalProfiles.polynomial_over_prime
#print axioms Arxiv.«2607.08366».CriticalProfiles.eventually_modulus

end Arxiv.«2607.08366».CriticalProfiles
