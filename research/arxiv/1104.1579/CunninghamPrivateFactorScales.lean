import CunninghamPrivateFactorMass
import CunninghamPrimeSieveDistribution
import Mathlib.NumberTheory.Chebyshev

/-! The eighth-root cutoff has full log-log mass to first order and keeps
all pair products inside the quarter-level Bombieri–Vinogradov estimate. -/
namespace CunninghamChain.PrivateFactors
open Finset Filter Real Topology ElliottHalberstamConjecture PrimeSeedSieve
noncomputable section

def sampleCut (x : ℕ) := ⌊(x:ℝ)^(1/8:ℝ)⌋₊
def loglogN (x : ℕ) := log (log x)

theorem loglog_top : Tendsto loglogN atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem sampleCut_top : Tendsto sampleCut atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)

theorem moving_mass : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    loglogN x + log (1/8:ℝ) - (2*H+1) ≤ mass (moduli H (sampleCut x)) := by
  filter_upwards [sampleCut_top.eventually mass_lower,eventually_ge_atTop 2] with x base hx H
  have xp : 1<(x:ℝ) := by exact_mod_cast (show 1<x by omega)
  have power := Nat.lt_floor_add_one ((x:ℝ)^(1/8:ℝ))
  have ll := log_le_log (rpow_pos_of_pos (by linarith : (0:ℝ)<x) _) power.le
  rw [log_rpow (by linarith : (0:ℝ)<x)] at ll
  have hl := log_le_log (mul_pos (by norm_num : (0:ℝ)<1/8) (log_pos xp)) ll
  rw [log_mul (by norm_num) (log_pos xp).ne'] at hl
  have h := window_mass H (sampleCut x)
  dsimp [loglogN]
  change log (1/8:ℝ)+log (log x) ≤ log (log ((sampleCut x:ℝ)+1)) at hl
  linarith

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

theorem discrepancy_small (bv : PrimeSeedSieve.BombieriVinogradov) :
    ∀ᶠ x : ℕ in atTop, ∑ k∈Icc 1 (sampleCut x*sampleCut x),E x k ≤ x.primeCounting := by
  obtain ⟨C,cp,all⟩ := bv (1/4) (by norm_num) 2 (by norm_num)
  have top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [top.eventually_ge_atTop (4*C),prime_count_lower,eventually_ge_atTop 3] with x high count hx
  have lp : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have cutoff_le : sampleCut x*sampleCut x ≤ ⌊(x:ℝ)^(1/4:ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    have floor := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x : (0:ℝ)≤x) (1/8:ℝ))
    change ((sampleCut x:ℕ):ℝ) ≤ _ at floor
    calc
      _ ≤ ((x:ℝ)^(1/8:ℝ))*((x:ℝ)^(1/8:ℝ)) := by gcongr
      _ = _ := by rw [←rpow_add (by exact_mod_cast (show 0<x by omega) : (0:ℝ)<x)];norm_num
  have sub := Icc_subset_Icc_right (a:=1) cutoff_le
  apply (sum_le_sum_of_subset_of_nonneg sub (fun k hk _ => E_nonneg x k (mem_Icc.mp hk).1)).trans
  apply (all x (by omega)).trans
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  apply (div_le_iff₀ (sq_pos_of_pos lp)).mpr
  calc
    C*(x:ℝ) ≤ C*(4*x.primeCounting*log x) := by gcongr
    _ ≤ (log x)*(x.primeCounting*log x) := by
      rw [show C*(4*x.primeCounting*log x)=4*C*(x.primeCounting*log x) by ring]
      exact mul_le_mul_of_nonneg_right high (by positivity)
    _ = _ := by ring

#print axioms moving_mass
#print axioms discrepancy_small
end
end CunninghamChain.PrivateFactors
