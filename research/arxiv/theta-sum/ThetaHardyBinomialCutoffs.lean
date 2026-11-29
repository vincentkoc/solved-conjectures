import ThetaHardyBinomialBlocks

/-! Reconstruct finite extrapolating cutoffs from the same k Mellin samples in Haar L². -/
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyBinomialCutoffs
open ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaHardyEndpointWeights
open ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators

def sections (k : ℕ) (d : ℝ) (N : ℕ) : H :=
  ∑ i∈range N,weight k d (i+1) • (cutoff (i+1)-cutoff i)
def predictor (k : ℕ) {d : ℝ} (hd : 0<d) : H :=
  ∑ j∈range k,coefficient k j • markL2 (degree_pos hd j)

lemma combine (k : ℕ) (d : ℝ) (N : ℕ) :
    sections k d N=∑ j∈range k,coefficient k j • smooth (degree d j) N := by
  simp only [sections,smooth,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←Finset.sum_smul,expansion]

theorem converges (k : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (sections k d) atTop (𝓝 (predictor k hd)) := by
  unfold predictor
  have s := tendsto_finsetSum (range k) (fun j _ => (to_mark (degree_pos hd j)).const_smul (coefficient k j))
  exact s.congr (fun N => (combine k d N).symm)

lemma summation {k : ℕ} (hk : 0<k) (d : ℝ) {N : ℕ} (hN : 1≤N) :
    sections k d N-endpoint=weight k d N • (cutoff N-endpoint)+tails k d 1 N := by
  induction N,hN using Nat.le_induction with
  | base =>
    simp [sections,tails,cutoff,ThetaHardyEndpointRows.sections,weight,loss,ThetaHardyEndpointBlocks.one_multiplier,
      zero_pow hk.ne']
  | succ n hn ih =>
    rw [show sections k d (n+1)=sections k d n+weight k d (n+1) • (cutoff (n+1)-cutoff n) from sum_range_succ ..,
      show tails k d 1 (n+1)=tails k d 1 n+step k d n • (cutoff n-endpoint) from sum_Ico_succ_top hn _]
    rw [add_sub_right_comm,ih,step,sub_smul,smul_sub,smul_sub,smul_sub,smul_sub]
    abel

#print axioms converges
#print axioms summation
end Arxiv.«2501.03234».ThetaHardyBinomialCutoffs
