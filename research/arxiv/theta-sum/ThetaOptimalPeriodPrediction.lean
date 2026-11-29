import ThetaOptimalPeriodLoss
import ThetaConductorPredictionError

/-! Exact optimized mean-square prediction rate for the original prime theta sum. -/
namespace Arxiv.«2501.03234».ThetaOptimalPeriodPrediction
open Filter Topology Real ThetaConductorPredictionError ThetaPrimeDivisibleMass ThetaNaturalPrimeMeans
open ThetaOptimalPeriodLoss ThetaDisjointPrimeCofactors ThetaPeriodBudgetCalibration ThetaPeriodMeans
open ThetaLCMPredictionLimit ThetaPrimePeriodPrices ThetaCharacterPrimeMeans
noncomputable section

def sampleError (g : ℕ → ℝ) := primeMean (fun p => (((S p:ℝ)/p-log p/2)-g p)^2)

theorem optimal (hAP : ProgressionMangoldt) {B : ℕ} (hb : 0 < B) :
    (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ g : ℕ → ℝ,OnMod m g ∧ Tendsto (sampleError g) atTop (𝓝 (best B))) ∧
    ∀ m : ℕ, 0 < m → m ≤ B → ∀ g : ℕ → ℝ,OnMod m g → ∃ L : ℝ,
      best B ≤ L ∧ Tendsto (sampleError g) atTop (𝓝 L) := by
  obtain ⟨lower,m,hm,hM,e⟩ := bounds hb
  constructor
  · obtain ⟨g,hg,h⟩ := (projection hAP m hm).1
    exact ⟨m,hm,hM,g,hg,e ▸ h⟩
  · intro n hn hB g hg
    obtain ⟨L,hL,h⟩ := (projection hAP n hn).2 g hg
    exact ⟨L,(lower n hn hB).trans hL,h⟩

theorem lcm_budget (hAP : ProgressionMangoldt) :
    Tendsto (fun Y : ℕ => price (Nat.lcmUpto Y)/scale Y) atTop (𝓝 1) := by
  have H := (prices hAP 0).2
  have L := (H.log one_ne_zero).div_atTop log_top
  have T := H.mul ((tendsto_const_nhds (x:=(1:ℝ))).add L)
  rw [add_zero,mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ),H.eventually_const_lt zero_lt_one] with Y hy h
  have yp := Nat.cast_pos (α:=ℝ).mpr (show 0 < Y by omega)
  have lp := (div_pos_iff_of_pos_right yp).mp h
  have yl := log_pos (Nat.one_lt_cast.mpr hy)
  change (log (Nat.lcmUpto Y)/Y)*(1+log (log (Nat.lcmUpto Y)/Y)/log Y)=_
  rw [log_div lp.ne' yp.ne']
  unfold scale price
  field_simp;ring

theorem efficient (hAP : ProgressionMangoldt) :
    Tendsto (fun Y => missing (Nat.lcmUpto Y)/best (Nat.lcmUpto Y)) atTop (𝓝 1) := by
  have grow : Tendsto Nat.lcmUpto atTop atTop := tendsto_atTop_mono'
    atTop (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact Nat.le_of_dvd (Nat.lcmUpto_pos _) (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))) tendsto_id
  have upper := (lcm_budget hAP).mul (ThetaLCMPredictionLimit.original hAP)
  rw [one_mul] at upper
  have lower := (ThetaOptimalPeriodLoss.original hAP).comp grow
  have H := upper.div lower ThetaPrimeDivisibleMass.positive.ne'
  rw [div_self ThetaPrimeDivisibleMass.positive.ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ),(lcm_budget hAP).eventually_const_lt zero_lt_one] with Y hy h
  have sp := scale_pos hy
  have pp := (div_pos_iff_of_pos_right sp).mp h
  change ((price _/scale Y)*(scale Y*missing _))/(price _*best _)=_
  rw [←mul_assoc,div_mul_cancel₀ _ sp.ne',mul_div_mul_left _ _ pp.ne']

theorem original (hAP : ProgressionMangoldt) :
    0 < constantSum ∧ Tendsto (fun B : ℕ => (log B*log (log B))*best B) atTop (𝓝 constantSum) ∧
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*missing (Nat.lcmUpto Y)) atTop (𝓝 constantSum) :=
  ⟨ThetaPrimeDivisibleMass.positive,ThetaOptimalPeriodLoss.original hAP,ThetaLCMPredictionLimit.original hAP⟩

#print axioms optimal
#print axioms lcm_budget
#print axioms efficient
#print axioms original
end
end Arxiv.«2501.03234».ThetaOptimalPeriodPrediction
