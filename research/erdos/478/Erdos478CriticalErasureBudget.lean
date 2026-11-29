import Erdos478CriticalErasureClusters

/-! Retaining a fixed upper bound for the two factorial gap lengths removes
the harmonic losses from the simultaneous resultant budget. -/
namespace Erdos478.CriticalErasures
open Finset Real Filter Topology PrimeSpacing
noncomputable section

theorem critical_budget {K X : ℕ} {δ : ℝ} (nonneg : 0≤δ) (unit : δ≤1)
    (large : 2*K+2≤X) (logs : 2≤log X) :
    budget K (⌊2*δ*(X:ℝ)/log X⌋₊+K) ≤
      4*(K:ℝ)^4*δ*X + 2*((K:ℝ)+1)*K^4*log X := by
  let t := 2*δ*(X:ℝ)/log X
  have xx : (2:ℝ)≤X := by exact_mod_cast (by omega : 2≤X)
  have ll : 0<log X := by linarith
  have fit : (2:ℝ)*K+2≤X := by exact_mod_cast large
  have floor : (⌊t⌋₊:ℝ)≤t := Nat.floor_le (by dsimp [t];positivity)
  have tx : t≤X := by
    apply (div_le_iff₀ ll).mpr
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*δ≤log X) (Nat.cast_nonneg X)).trans_eq (mul_comm ..)
  have logbound : log ((⌊t⌋₊:ℝ)+K+K+2)≤2*log X := by
    have top : (⌊t⌋₊:ℝ)+K+K+2≤(X:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr xx) (Nat.cast_nonneg X)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) top
  unfold budget
  push_cast
  change ((⌊t⌋₊:ℝ)+K+1)*K^4*log ((⌊t⌋₊:ℝ)+K+K+2)≤_
  calc
    _ ≤ ((⌊t⌋₊:ℝ)+K+1)*K^4*(2*log X) := mul_le_mul_of_nonneg_left logbound (by positivity)
    _ ≤ (t+K+1)*K^4*(2*log X) := by gcongr
    _ = _ := by dsimp [t];field_simp;ring

theorem normalized_remainder (K : ℕ) :
    Tendsto (fun X : ℕ => (sqrt X+1+4*((K:ℝ)+1)*K^4)*log X/X) atTop (𝓝 0) := by
  have sq : Tendsto (fun X : ℕ => log X/sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lx : Tendsto (fun X : ℕ => log X/X) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := sq.add (lx.const_mul (1+4*((K:ℝ)+1)*K^4))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with X pos
  have xx : 0<(X:ℝ) := Nat.cast_pos.mpr pos
  have ss := Real.sqrt_pos.mpr xx
  change log X / sqrt X + _*(log X/X)=_
  have eq : log X/sqrt X=sqrt X*log X/X := by
    apply (div_eq_div_iff ss.ne' xx.ne').mpr
    calc
      log X*X=log X*(sqrt X*sqrt X) := by rw [Real.mul_self_sqrt xx.le]
      _=sqrt X*log X*sqrt X := by ring
  rw [eq]
  ring

#print axioms critical_budget
#print axioms normalized_remainder
end
end Erdos478.CriticalErasures
