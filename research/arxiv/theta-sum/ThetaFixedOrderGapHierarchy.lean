import ThetaFixedOrderInteractionGap
import ThetaFixedOrderOptimalFits

/-! Successive fixed interaction orders strictly improve the remaining loss on the scale of that loss. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderGapHierarchy
open ThetaFixedOrderFourierLoss (extra floorRisk)
open ThetaFixedOrderResidueTables (level)
open ThetaDisjointPrimeCofactors (missing)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaConductorModelMean (coefficient)
open ThetaThreePrimeInteractionGap (sqrt_grows)

def gap (r H : ℕ) := floorRisk r H-missing (level H)
lemma gap_nonneg (r H : ℕ) : 0≤gap r H := by
  simp only [gap,floorRisk,add_sub_cancel_left,extra]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma compare {u v x t C c : ℝ} (k : ℕ) (xp : 0<x) (tp : 0<t) (cp : 0<c) (Cp : 0<C)
    (up : x^(k+1)*u≤C) (lo : c<(x*t)^k*v) : u/v≤C/c*(t^k/x) := by
  have den := pow_pos (mul_pos xp tp) k
  have pos := pos_of_mul_pos_right (cp.trans lo) den.le
  have hu : u≤C/x^(k+1) := (le_div_iff₀ (pow_pos xp _)).mpr (by simpa only [mul_comm u] using up)
  have hv : c/(x*t)^k≤v := ((div_lt_iff₀ den).mpr (by simpa only [mul_comm v] using lo)).le
  calc u/v≤(C/x^(k+1))/(c/(x*t)^k) := div_le_div₀ (div_nonneg Cp.le (pow_pos xp _).le) hu (div_pos cp den) hv
       _=C/c*(t^k/x) := by rw [mul_pow,pow_succ];field_simp [xp.ne',tp.ne',cp.ne']

theorem original (hAP : ProgressionMangoldt) (r : ℕ) :
    Tendsto (fun H => gap (r+1) H/gap r H) atTop (𝓝 0) := by
  obtain ⟨c,cp,lower⟩ := ThetaFixedOrderInteractionGap.lower hAP r
  let C := max 1 (coefficient+1)
  have Cp : 0<C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have strict : coefficient<C := (lt_add_one _).trans_le (le_max_right _ _)
  have loglim := (((Real.isLittleO_pow_log_id_atTop (n:=r+1)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).comp sqrt_grows).const_mul (C/c)
  rw [mul_zero] at loglim
  apply squeeze_zero' _ _ loglim
  · exact Filter.Eventually.of_forall (fun H => div_nonneg (gap_nonneg _ H) (gap_nonneg _ H))
  · filter_upwards [lower,ThetaFixedOrderInteractionGap.upper hAP (Nat.succ_pos r) strict,
      sqrt_grows.eventually (eventually_ge_atTop 2)] with H b a hx
    have xp : 0<(H.sqrt:ℝ) := Nat.cast_pos.mpr (by omega)
    exact compare (r+1) xp (log_pos (Nat.one_lt_cast.mpr hx)) cp Cp a.le b

end Arxiv.«2501.03234».ThetaFixedOrderGapHierarchy
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapHierarchy.original
