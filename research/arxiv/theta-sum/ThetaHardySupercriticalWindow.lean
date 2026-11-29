import ThetaHardySupercritical

/-! Uniform approximation of every odd-prime error below X by the logarithm of its relative location. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySupercriticalWindow
open ThetaHardyDegreeScale ThetaHardySupercritical ThetaHardyCrossoverRows ThetaHardyCenterAsymptotic
open ThetaHardyBinomialResidual ThetaDiagonalConstant

def centered (d : ℝ) (k X p : ℕ) := discrepancy k d p-mainTerm d k X-shift d
def location (X p : ℕ) := (log X-log p)/2
def width (d : ℝ) (k X : ℕ) :=
  |centerSum k d-log k/(2*d)-shift d|+powerCost d*(ratio d k X)^(-(1/d))

theorem bound {d : ℝ} (hd : 0<d) {k p X : ℕ} [Fact p.Prime] (hp : p%2=1) (hle : p≤X) (hk : 0<k) :
    |centered d k X p-location X p|≤width d k X := by
  have pp := (Fact.out : p.Prime).pos
  have e : centered d k X p-location X p=(centerSum k d-log k/(2*d)-shift d)+missed k d p := by
    rw [centered,identity hp,log_ratio hd hk (pp.trans_le hle),location]
    ring
  have pr : ratio d k X≤ratio d k p := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (rpow_pos_of_pos (Nat.cast_pos.mpr pp) d) (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hd.le)
  have xr : 0<ratio d k X := div_pos (Nat.cast_pos.mpr hk) (rpow_pos_of_pos (Nat.cast_pos.mpr (pp.trans_le hle)) d)
  have t := rpow_le_rpow_of_nonpos xr pr (neg_nonpos.mpr (one_div_pos.mpr hd).le)
  rw [e]
  exact (abs_add_le ..).trans (add_le_add le_rfl ((remainder hd hk pp).trans
    (mul_le_mul_of_nonneg_left t (by unfold powerCost;positivity))))

theorem vanishes {d : ℝ} (hd : 0<d) {k : ℕ → ℕ}
    (h : Tendsto (fun X => ratio d (k X) X) atTop atTop) :
    Tendsto (fun X => width d (k X) X) atTop (𝓝 0) := by
  have K : Tendsto k atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply tendsto_atTop_mono' atTop _ h
    filter_upwards [eventually_ge_atTop 1] with X hx
    exact div_le_self (Nat.cast_nonneg _) (one_le_rpow (by exact_mod_cast hx) hd.le)
  have A := (((ThetaHardyCenterAsymptotic.original hd).comp K).sub_const (shift d)).abs
  have B := ((tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp h).const_mul (powerCost d)
  simpa only [Function.comp_apply,width,sub_self,abs_zero,mul_zero,add_zero] using A.add B

#print axioms bound
#print axioms vanishes
end Arxiv.«2501.03234».ThetaHardySupercriticalWindow
