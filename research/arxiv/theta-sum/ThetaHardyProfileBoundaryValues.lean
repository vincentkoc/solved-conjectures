import ThetaHardyHolomorphicRemainder
import ThetaHardyMellinRate

/-! The holomorphic remainder agrees almost surely with the centered Hardy mark at every fixed positive degree. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real Complex
namespace Arxiv.«2501.03234».ThetaHardyProfileBoundaryValues
open ThetaHardyHolomorphicRemainder ThetaHardyEndpointPowerSaving ThetaHardyProfileMajorants
open ThetaHardyMellinKernel ThetaHardyMellinRate ThetaHardyEndpointBlocks ThetaHardyEndpointDenominators
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointWeights ThetaHardyEndpointRows ThetaProfiniteUnits

lemma mode_real (d : ℝ) (n : ℕ) : mode n (d:ℂ)=(multiplier d (n+1):ℝ) := by
  have e : (↑(n+1):ℝ)=frequency n := by simp [frequency]
  rw [mode,multiplier,e,one_div,Real.rpow_def_of_pos (inv_pos.mpr (pos n)),Real.log_inv,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma piece_real (d : ℝ) (x : G) (n : ℕ) :
    piece x n (d:ℂ)=(decrement d (n+1)*remainder n x:ℝ) := by
  simp [piece,kernel,mode_real,decrement]

def weightedPrefix (d : ℝ) (N : ℕ) : H := ∑ i ∈ range N,decrement d (i+1) • (cutoff (i+1)-endpoint)

lemma partial_eq (d : ℝ) (N : ℕ) : weightedPrefix d N=tails d 1 (N+1) := by
  simp [weightedPrefix,tails,sum_Ico_eq_sum_range,Nat.add_comm]

theorem convergence {d : ℝ} (hd : 0 < d) : Tendsto (weightedPrefix d) atTop (𝓝 (markL2 hd-endpoint)) := by
  have p : Tendsto (fun N : ℕ => multiplier d (N+1)) atTop (𝓝 0) := by
    have e (N : ℕ) : multiplier d (N+1)=(↑(N+1):ℝ)^(-d) := by
      rw [Real.rpow_neg (by positivity)]
      rw [multiplier,one_div,inv_rpow (by positivity : (0:ℝ)≤↑(N+1))]
    simp_rw [e]
    exact (tendsto_rpow_neg_atTop hd).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have R := ((ThetaHardyHyperbolicEndpoint.limit.comp (tendsto_add_atTop_nat 1)).sub_const endpoint)
  have Z := p.smul R
  have T := (((to_mark hd).comp (tendsto_add_atTop_nat 1)).sub_const endpoint).sub Z
  simp only [zero_smul,sub_zero] at T
  apply T.congr'
  apply Eventually.of_forall
  intro N
  change smooth d (N+1)-endpoint-multiplier d (N+1) • (cutoff (N+1)-endpoint)=_
  rw [partial_eq,summation d (Nat.succ_pos _)]
  abel

lemma ae_partial (d : ℝ) (N : ℕ) : ∀ᵐ x ∂haar, (weightedPrefix d N x:ℂ)=∑ n ∈ range N,piece x n (d:ℂ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum (range N) (fun i => decrement d (i+1) • (cutoff (i+1)-endpoint)),
    (eventually_all_finset (range N)).mpr (fun n _ => (Lp.coeFn_smul (decrement d (n+1)) (cutoff (n+1)-endpoint)).and
      (Lp.coeFn_sub (cutoff (n+1)) endpoint))] with x he hn
  rw [show weightedPrefix d N x=∑ n ∈ range N,(decrement d (n+1) • (cutoff (n+1)-endpoint) : H) x from he,
    Complex.ofReal_sum]
  apply sum_congr rfl
  intro n nh
  rw [piece_real]
  apply congrArg Complex.ofReal
  exact (hn n nh).1.trans (congrArg (fun y : ℝ => decrement d (n+1)*y) (hn n nh).2)

theorem agrees {d : ℝ} (hd : 0 < d) : ∀ᵐ x ∂haar,continuation x (d:ℂ)=(centered d x:ℝ) := by
  obtain ⟨ns,hns,h⟩ := (tendstoInMeasure_of_tendsto_Lp (convergence hd)).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr (ae_partial d),almost_all,Lp.coeFn_sub (markL2 hd) endpoint,coe_mark hd]
    with x hx hv hr he hm
  have dz : (d:ℂ)∈domain := (neg_lt_zero.mpr saving_pos).trans hd
  have H := (((summable hr dz).of_norm.hasSum.tendsto_sum_nat).comp hns.tendsto_atTop)
  have J := Complex.continuous_ofReal.continuousAt.tendsto.comp hx
  have eq : (∑' n,piece x n (d:ℂ))=(((markL2 hd-endpoint : ThetaHardyEndpointRows.H) x):ℝ) := by
    apply tendsto_nhds_unique H
    apply J.congr'
    exact Eventually.of_forall fun n => hv (ns n)
  rw [continuation,eq,he,Pi.sub_apply,hm,Complex.ofReal_sub]
  ring

#print axioms convergence
#print axioms agrees
end Arxiv.«2501.03234».ThetaHardyProfileBoundaryValues
