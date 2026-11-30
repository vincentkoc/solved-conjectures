import ThetaPeriodicCorrelationWitness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prime counts at fixed integer multiples, normalized once at the original variable. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedMultiplePrimeCounts
open ThetaNaturalPrimeMeans (ProgressionMangoldt)

theorem original (hAP : ProgressionMangoldt) {k : ℕ} (hk : 0<k) :
    Tendsto (fun x : ℕ => ((k*x).primeCounting:ℝ)*log x/x) atTop (𝓝 (k:ℝ)) := by
  have grow : Tendsto (fun x : ℕ => k*x) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left x hk) tendsto_id
  have hπ := ((ThetaPeriodicCorrelationWitness.pnt hAP).comp grow).const_mul (k:ℝ)
  have log_top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have inv := (tendsto_inv_atTop_zero.comp log_top).const_mul (log k)
  have den := inv.add_const 1
  simp only [mul_zero,zero_add] at den
  have lim := hπ.div den one_ne_zero
  rw [mul_one,div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have xp : 0<(x:ℝ) := Nat.cast_pos.mpr (by omega)
  have kp := Nat.cast_pos (α:=ℝ).mpr hk
  have lx : 0<log x := log_pos (Nat.one_lt_cast.mpr hx)
  have kl : 0≤log k := log_nonneg (by exact_mod_cast hk)
  have s : log k+log x≠0 := (add_pos_of_nonneg_of_pos kl lx).ne'
  change ((k:ℝ)*(((k*x).primeCounting:ℝ)*log (↑(k*x))/(↑(k*x):ℝ)))/(log k*(log x)⁻¹+1)=_
  rw [Nat.cast_mul,log_mul kp.ne' xp.ne']
  field_simp [xp.ne',kp.ne',lx.ne',s]

end Arxiv.«2501.03234».ThetaFixedMultiplePrimeCounts
#print axioms Arxiv.«2501.03234».ThetaFixedMultiplePrimeCounts.original
