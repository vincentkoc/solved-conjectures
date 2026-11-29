import Erdos478StartHeightPrimeCount
import Erdos478PowerMomentExceptions

/-! # Polynomially sparse exceptions to the rational-start height bound -/
namespace Erdos478.RationalStarts
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

def powerCut (e : ℝ) (p : ℕ) := ⌊(p:ℝ)^e⌋₊

theorem power_count {e : ℝ} (he : 0≤e) (elt : e≤1) {X : ℕ} (hx : 2≤X) :
    ((badPrimes (powerCut e) X).card:ℝ)≤(costConstant/log 2)*(X:ℝ)^e*(log X)^3 := by
  let Q := badPrimes (powerCut e) X
  let M := powerCut e X
  have x : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have floor : (M:ℝ)≤(X:ℝ)^e := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  have mx : M≤X := by exact_mod_cast floor.trans ((rpow_le_rpow_of_exponent_le x elt).trans_eq (rpow_one _))
  have bad (p : ℕ) (h : p∈Q) : p.Prime ∧ SmallLift p M := by
    obtain ⟨pr,small⟩ := mem_filter.mp h
    obtain ⟨px,hp⟩ := Nat.mem_primesLE.mp pr
    exact ⟨hp,small_mono (Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr px) he)) small⟩
  have bound := weight_bound Q mx hx bad
  have lower := sum_le_sum (fun p (h : p∈Q) => log_le_log (by norm_num : (0:ℝ)<2)
    (Nat.cast_le.mpr (bad p h).1.two_le))
  rw [sum_const,nsmul_eq_mul] at lower
  have est := lower.trans bound
  change (Q.card:ℝ)≤_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  apply est.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left floor cost_pos.le)
    (pow_nonneg (log_nonneg x) _)

theorem power_sparse {e r : ℝ} (he : 0≤e) (ee : e≤1) (er : e<r) :
    ∀ᶠ X : ℕ in atTop, ((badPrimes (powerCut e) X).card:ℝ)≤(X:ℝ)^r/2 := by
  have decay := (isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr er)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun X : ℕ => (costConstant/log 2)*((log (X:ℝ))^3/(X:ℝ)^(r-e))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,mul_zero] using
      decay.const_mul (costConstant/log 2)
  filter_upwards [eventually_ge_atTop 2,lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with X hx lt
  have pos : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  rw [←mul_div_assoc,div_lt_iff₀ (rpow_pos_of_pos pos _)] at lt
  have major := mul_le_mul_of_nonneg_right lt.le (rpow_nonneg pos.le e)
  apply (power_count he ee hx).trans
  rw [show r=(r-e)+e by ring,rpow_add pos]
  linarith only [major]

#print axioms powerCut
#print axioms power_count
#print axioms power_sparse
end
end Erdos478.RationalStarts
