import Erdos478ProjectivePrimeDegreeCover
import Erdos478CertifiedLengthDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The projective and sporadic degree exceptions have relative density zero
among rational primes. The analytic input is the ordinary prime-count scale. -/
namespace Erdos478.PoissonGaps
open Finset Filter PrimeLengthSieve
open scoped Classical Topology
noncomputable section

theorem exceptional_envelope (N : ℕ) (hn : 1≤N) :
    ((N.primesLE.filter exceptionalDegree).card:ℝ)≤
      (32+3/Real.log 2)*Real.sqrt N*(1+Real.log N) := by
  have one : (1:ℝ)≤N := by exact_mod_cast hn
  have non : 0≤Real.log N := Real.log_nonneg one
  have sqrt1 : 1≤Real.sqrt N := Real.one_le_sqrt.mpr one
  have sq : (N.sqrt:ℝ)≤Real.sqrt N :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  have lb := Real.natLog_le_logb N 2
  rw [Real.logb] at lb
  simp only [Nat.cast_ofNat] at lb
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have count : ((N.primesLE.filter exceptionalDegree).card:ℝ)≤
      24+((Nat.log 2 N:ℝ)+1)+((N.sqrt:ℝ)+1)*((Nat.log 2 N:ℝ)+2) := by
    exact_mod_cast exceptional_prime_count N
  have den : 0≤(Real.log 2)⁻¹ := inv_nonneg.mpr l2.le
  have ally : Real.log N/Real.log 2≤Real.sqrt N*(Real.log N/Real.log 2) :=
    le_mul_of_one_le_left (by positivity) sqrt1
  calc
    _ ≤ _ := count
    _ ≤ 24+(Real.log N/Real.log 2+1)+(Real.sqrt N+1)*(Real.log N/Real.log 2+2) := by gcongr
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at ally ⊢
      nlinarith [mul_nonneg (Real.sqrt_nonneg (N:ℝ)) non,
        mul_nonneg (Real.sqrt_nonneg (N:ℝ)) den,
        mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (mul_nonneg non den)]

theorem exceptional_weight_zero :
    Tendsto (fun N : ℕ => ((N.primesLE.filter exceptionalDegree).card:ℝ)*Real.log N/N)
      atTop (𝓝 0) := by
  let U (N : ℕ) := (N:ℝ)^(1/4:ℝ)
  have grows : Tendsto U atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have tiny : Tendsto (fun N : ℕ => Real.log N/U N) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun N : ℕ => 1/U N) atTop (𝓝 0) := by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp grows)
  have upper := (tendsto_const_nhds (x:=32+3/Real.log 2)).mul ((inv.add tiny).mul tiny)
  simp only [zero_add,mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_ge_atTop 1] with N hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hn))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with N hn
    have pos : 0<(N:ℝ) := by exact_mod_cast hn
    have pU : 0<U N := Real.rpow_pos_of_pos pos _
    have sq : U N^2=Real.sqrt N := by
      rw [Real.sqrt_eq_rpow];dsimp [U]
      rw [←Real.rpow_mul_natCast pos.le];norm_num
    have four : U N^4=(N:ℝ) := by
      dsimp [U];rw [←Real.rpow_mul_natCast pos.le];norm_num
    have h := mul_le_mul_of_nonneg_right (exceptional_envelope N hn) (Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hn))
    change _≤(32+3/Real.log 2)*((1/U N+Real.log N/U N)*(Real.log N/U N))
    apply (div_le_iff₀ pos).mpr
    refine h.trans (le_of_eq ?_)
    rw [←sq]
    field_simp
    ring_nf
    rw [four]
    ring

theorem exceptional_prime_fraction (pnt : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N)
    atTop (𝓝 1)) : Tendsto (fun N : ℕ => ((N.primesLE.filter exceptionalDegree).card:ℝ)/N.primeCounting) atTop (𝓝 0) := by
  have rat := exceptional_weight_zero.div pnt (by norm_num)
  simp only [zero_div] at rat
  apply rat.congr'
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hN : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hlog := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change (_*Real.log (N:ℝ)/(N:ℝ))/(_*Real.log (N:ℝ)/(N:ℝ))=_
  simp only [div_div_div_cancel_right₀ hN.ne',mul_div_mul_right _ _ hlog.ne']

#print axioms exceptional_envelope
#print axioms exceptional_weight_zero
#print axioms exceptional_prime_fraction
end
end Erdos478.PoissonGaps
