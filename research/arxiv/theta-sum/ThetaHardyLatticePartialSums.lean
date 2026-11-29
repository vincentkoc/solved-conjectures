import ThetaHardyFixedLatticeRate
import ThetaHardyProfileMajorants

/-! The model error is an L² limit of partial sums with nonnegative lattice increments. -/
noncomputable section
open Filter Topology Finset MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyLatticePartialSums
open ThetaHardyBinomialCutoffs ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaProfiniteUnits
open ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyHyperbolicEndpoint ThetaHardyProfileMajorants

def prefixSum (k : ℕ) (d : ℝ) (N : ℕ) : H := ∑ i∈range N,step k d (i+1) • (cutoff (i+1)-endpoint)

lemma partial_eq (k : ℕ) (d : ℝ) (N : ℕ) : prefixSum k d N=tails k d 1 (N+1) := by
  simp [prefixSum,tails,sum_Ico_eq_sum_range,Nat.add_comm]

theorem convergence {k : ℕ} (hk : 0<k) {d : ℝ} (hd : 0<d) :
    Tendsto (prefixSum k d) atTop (𝓝 (predictor k hd-endpoint)) := by
  have L := ((converges k hd).comp (tendsto_add_atTop_nat 1)).sub_const endpoint
  have R := ((ThetaHardyHyperbolicEndpoint.limit.comp (tendsto_add_atTop_nat 1)).sub_const endpoint).norm
  have Z : Tendsto (fun N : ℕ => weight k d (N+1) • (cutoff (N+1)-endpoint)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun N => ?_) (by simpa using R)
    rw [norm_smul,Real.norm_of_nonneg (bounded hd.le (Nat.succ_pos N) k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bounded hd.le (Nat.succ_pos N) k).2
  have T := L.sub Z
  rw [sub_zero] at T
  apply T.congr'
  filter_upwards with N
  rw [partial_eq]
  change sections k d (N+1)-endpoint-weight k d (N+1) • (cutoff (N+1)-endpoint)=_
  rw [summation hk d (Nat.succ_pos _)]
  abel

lemma pointwise (k : ℕ) (d : ℝ) (N : ℕ) :
    ∀ᵐ x ∂haar,prefixSum k d N x=∑ n∈range N,step k d (n+1)*remainder n x := by
  let U (n : ℕ) : H := step k d (n+1) • (cutoff (n+1)-endpoint)
  filter_upwards [Lp.coeFn_fun_finsetSum (range N) U,(eventually_all_finset (range N)).mpr (fun n _ =>
    (Lp.coeFn_smul (step k d (n+1)) (cutoff (n+1)-endpoint)).and (Lp.coeFn_sub (cutoff (n+1)) endpoint))] with x A B
  change (∑ n∈range N,U n) x=_ at A ⊢
  rw [A];apply sum_congr rfl
  intro n hn
  exact (B n hn).1.trans (congrArg (fun y : ℝ => step k d (n+1)*y) (B n hn).2)

#print axioms convergence
#print axioms pointwise
end Arxiv.«2501.03234».ThetaHardyLatticePartialSums
