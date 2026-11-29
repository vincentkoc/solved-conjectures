import CunninghamPrivateFactorScales

/-! Bombieri–Vinogradov gives arbitrary logarithmic saving relative
to the number of sampled primes for a fourth-root level. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real PrimeSeedSieve ElliottHalberstamConjecture Topology Asymptotics

private theorem prime_count_lower : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 4*x.primeCounting*log x := by
  have tend : Tendsto (fun x : ℕ => (x:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
    eventually_ge_atTop 2] with x h hx
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hl := (div_le_iff₀ (log_pos (by linarith : (1:ℝ)<x))).mp (Chebyshev.pi_ge x)
  have hlog : log ((x:ℝ)+1) ≤ 1/8*((x:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1≤(x:ℝ)+1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x+1)] using h
  have ht : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  nlinarith only [hlog,hl,hx',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) x)]

theorem relative_discrepancy (bv : BombieriVinogradov) (k : ℕ) :
    Tendsto (fun x : ℕ => (log x)^k*(∑ m∈Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊,E x m)/x.primeCounting)
      atTop (𝓝 0) := by
  obtain ⟨C,cp,all⟩ := bv (1/4) (by norm_num) ((k+2:ℕ):ℝ) (by positivity)
  have top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun x : ℕ => (4*C)/log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have lp : 0<log (x:ℝ) := log_pos (by exact_mod_cast (by omega : 1<x))
    have bp := sum_nonneg (s:=Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊) (fun m hm => E_nonneg x m (mem_Icc.mp hm).1)
    positivity
  filter_upwards [prime_count_lower,eventually_ge_atTop 3] with x lower hx
  have lp : 0<log (x:ℝ) := log_pos (by exact_mod_cast (by omega : 1<x))
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have err := all x (by omega)
  rw [rpow_natCast] at err
  have raw := (le_div_iff₀ (pow_pos lp (k+2))).mp err
  have up := mul_le_mul_of_nonneg_left lower cp.le
  rw [div_le_div_iff₀ pp lp]
  apply (mul_le_mul_iff_left₀ lp).mp
  rw [pow_add] at raw
  nlinarith only [raw,up]

#print axioms relative_discrepancy
end CunninghamChain.OrbitMoments
