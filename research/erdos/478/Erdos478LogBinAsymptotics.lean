import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Logarithmic cost of a dyadic partition of factorial multiplicities -/
namespace Erdos478.FactorialEntropy
open Filter Real
open scoped Topology
noncomputable section

theorem log_nat_top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem shift_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => ((n-j:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0] with n hj hn
  rw [Nat.cast_sub hj,sub_div,div_self (by exact_mod_cast Nat.ne_of_gt hn)]

theorem log_shift_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => log ((n-j:ℕ):ℝ)/log n) atTop (𝓝 1) := by
  have ratio := (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp (shift_ratio j)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (ratio.div_atTop log_nat_top)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop 1] with n hj hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ns : (0:ℝ)<((n-j:ℕ):ℝ) := by exact_mod_cast (show 0<n-j by omega)
  have lp : 0<log n := log_pos (by exact_mod_cast hn)
  dsimp only [Function.comp_apply]
  rw [log_div ns.ne' np.ne']
  field_simp
  ring

theorem log_bin_ratio :
    Tendsto (fun n : ℕ => log (Nat.log 2 (n-1)+1:ℕ)/log n) atTop (𝓝 0) := by
  let c : ℝ := 1/log 2+1
  have ltwo : 0<log 2 := log_pos (by norm_num)
  have cp : 0<c := by dsimp [c];positivity
  have vanish : Tendsto (fun n : ℕ => log (log n)/log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_top
  have hi := ((tendsto_const_nhds (x:=log c)).div_atTop log_nat_top).add vanish
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hi
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_nonneg (log_nonneg (by exact_mod_cast (show 1≤Nat.log 2 (n-1)+1 by omega))) (log_nonneg (by exact_mod_cast hn.le))
  · filter_upwards [log_nat_top.eventually_ge_atTop 1] with n hn
    have lpos : 0<log n := by linarith
    have bound : ((Nat.log 2 (n-1):ℕ):ℝ)≤log n/log 2 := by
      calc _ ≤ (Nat.log 2 n:ℝ) := by exact_mod_cast Nat.log_mono_right (Nat.sub_le n 1)
           _ ≤ _ := by simpa only [logb,Nat.cast_ofNat] using natLog_le_logb n 2
    have fit : ((Nat.log 2 (n-1)+1:ℕ):ℝ)≤c*log n := by
      rw [show c*log n=log n/log 2+log n by dsimp [c];ring,Nat.cast_add,Nat.cast_one]
      exact add_le_add bound hn
    have pos : (0:ℝ)<((Nat.log 2 (n-1)+1:ℕ):ℝ) := by positivity
    have le := log_le_log pos fit
    rw [log_mul cp.ne' lpos.ne'] at le
    change _≤log c/log n+log (log n)/log n
    rw [←add_div]
    exact div_le_div_of_nonneg_right le lpos.le

#print axioms shift_ratio
#print axioms log_shift_ratio
#print axioms log_bin_ratio
end
end Erdos478.FactorialEntropy
