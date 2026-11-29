import ThetaHardyMovingCutoff

/-! Once the next product layer has vanishing weight, a fixed finite number of layers represents the entire predictor in L². -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyTransitionCutoff
open ThetaHardyBinomialWeights ThetaHardyBinomialCutoffs ThetaHardyHyperbolicEndpoint ThetaHardyBinomialBlocks
open ThetaHardyEndpointPowerSaving ThetaHardyEndpointDenominators ThetaHardyEndpointRows

def rest (k : ℕ) (d : ℝ) (M N : ℕ) : H :=
  ∑ n∈Ico (M+1) N,step k d n • (cutoff n-cutoff M)

lemma identity (k : ℕ) (d : ℝ) {M N : ℕ} (h : M+1≤N) :
    ThetaHardyBinomialCutoffs.sections k d N-ThetaHardyBinomialCutoffs.sections k d M=
      weight k d N • (cutoff N-cutoff M)+rest k d M N := by
  induction N,h using Nat.le_induction with
  | base => simp [ThetaHardyBinomialCutoffs.sections,rest,sum_range_succ]
  | succ n hn ih =>
    have eq : ThetaHardyBinomialCutoffs.sections k d (n+1)=ThetaHardyBinomialCutoffs.sections k d n+
        weight k d (n+1) • (cutoff (n+1)-cutoff n) := sum_range_succ ..
    have ht : rest k d M (n+1)=rest k d M n+step k d n • (cutoff n-cutoff M) :=
      sum_Ico_succ_top hn _
    rw [eq,add_sub_right_comm,ih,ht,step,sub_smul]
    simp only [smul_sub]
    abel

theorem bound : ∃ A : ℝ,0<A ∧ ∀ (k : ℕ) {d : ℝ} (hd : 0<d) {M : ℕ},0<M →
    ‖predictor k hd-ThetaHardyBinomialCutoffs.sections k d M‖≤A*weight k d (M+1) := by
  obtain ⟨D,hD,H⟩ := power_saving
  have B {n : ℕ} (hn : 0<n) : ‖cutoff n-endpoint‖≤D := (H _ hn).trans (mul_le_of_le_one_right hD.le
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr saving_pos.le)))
  refine ⟨2*D,by positivity,?_⟩
  intro k d hd M hm
  have C {n : ℕ} (hn : 0<n) : ‖cutoff n-cutoff M‖≤2*D := by
    have t := dist_triangle (cutoff n) endpoint (cutoff M)
    simp only [dist_eq_norm] at t
    rw [norm_sub_rev endpoint] at t
    linarith only [t,B hn,B hm]
  apply le_of_tendsto (((converges k hd).sub_const (ThetaHardyBinomialCutoffs.sections k d M)).norm)
  filter_upwards [eventually_ge_atTop (M+1)] with N hn
  have np := (Nat.succ_pos M).trans_le hn
  have t : ‖rest k d M N‖≤(weight k d (M+1)-weight k d N)*(2*D) := by
    apply (norm_sum_le ..).trans
    rw [←telescopes k d hn,sum_mul]
    apply sum_le_sum
    intro n hn
    have sn := step_nonneg hd.le ((Nat.succ_pos M).trans_le (mem_Ico.mp hn).1) k
    rw [norm_smul,Real.norm_of_nonneg sn]
    exact mul_le_mul_of_nonneg_left (C ((Nat.succ_pos M).trans_le (mem_Ico.mp hn).1)) sn
  rw [identity k d hn]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg (bounded hd.le np k).1]
  have b := mul_le_mul_of_nonneg_left (C np) (bounded hd.le np k).1
  linarith only [b,t]

#print axioms identity
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyTransitionCutoff
