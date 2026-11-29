import Erdos478CriticalErasureBudget

/-! With the gap cutoff fixed, a sufficiently small positive multiple of p/log p
makes nearby pairs of collisions arbitrarily rare among the rational primes. -/
namespace Erdos478.CriticalErasures
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

theorem cluster_quantile (K : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ᶠ X : ℕ in atTop, primeFraction X (clumped K δ)<ε := by
  let c := log 2
  have cp : 0<c := log_pos (by norm_num)
  let δ := min 1 (ε*c/(32*((K:ℝ)^4+1)))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have prod := (le_div_iff₀ (by positivity : 0<32*((K:ℝ)^4+1))).mp (min_le_right 1 (ε*c/(32*((K:ℝ)^4+1))))
  change δ*(32*((K:ℝ)^4+1))≤ε*c at prod
  have coeff : 8*(K:ℝ)^4*δ<ε*c/2 := by nlinarith [mul_pos ep cp]
  have lx : Tendsto (fun X : ℕ => log X/X) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have err := (normalized_remainder K).add (lx.const_mul (2*ε))
  rw [mul_zero,add_zero] at err
  refine ⟨δ,dp,min_le_left ..,?_⟩
  filter_upwards [err.eventually_lt_const (by positivity : 0<ε*c/2),
    eventually_ge_atTop (2*K+2),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X rem large logs pc
  have xx : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have pos : (0:ℝ)<X := by linarith
  have ll := log_pos xx
  have bud := critical_budget dp.le (min_le_left ..) large logs
  have cnt := count_clumped K X (by omega) dp.le
  let B := ((Nat.primesLE X).filter (clumped K δ)).card
  have cap : (B:ℝ)*log X ≤ (sqrt X+1+4*((K:ℝ)+1)*K^4)*log X+(8*(K:ℝ)^4*δ)*X := by
    dsimp [B];linarith only [cnt,bud]
  change (sqrt X+1+4*((K:ℝ)+1)*K^4)*log X/X + 2*ε*(log X/X)<ε*c/2 at rem
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ pos] at rem
  have small := mul_lt_mul_of_pos_right coeff pos
  have cmp : log ((X:ℝ)+1)≤2*log X := by
    have two : (2:ℝ)≤X := by exact_mod_cast (by omega : 2≤X)
    have sq : (X:ℝ)+1≤(X:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr two) pos.le]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) sq
  have cheb := (div_le_iff₀ ll).mp (Chebyshev.pi_ge X)
  change (B:ℝ)/X.primeCounting<ε
  apply (div_lt_iff₀ (Nat.cast_pos.mpr pc)).mpr
  apply (mul_lt_mul_iff_left₀ ll).mp
  dsimp [c] at rem small
  nlinarith only [cap,rem,small,mul_le_mul_of_nonneg_left cmp ep.le,mul_le_mul_of_nonneg_left cheb ep.le]

#print axioms cluster_quantile
end
end Erdos478.CriticalErasures
