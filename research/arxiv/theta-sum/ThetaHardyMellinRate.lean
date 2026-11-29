import ThetaHardyEndpointBlocks

/-! A uniform O(d) boundary estimate in L² for the centered signed Hardy mark. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyMellinRate
open ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyHyperbolicEndpoint
open ThetaHardyEndpointWeights ThetaHardyEndpointBlocks ThetaHardyEndpointPaired

def tails (d : ℝ) (a b : ℕ) : H := ∑ n ∈ Ico a b,decrement d n • (cutoff n-endpoint)

lemma summation (d : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    smooth d N-endpoint=multiplier d N • (cutoff N-endpoint)+tails d 1 N := by
  induction N,hN using Nat.le_induction with
  | base => simp [smooth,cutoff,sections,tails,multiplier]
  | succ n hn ih =>
    rw [show smooth d (n+1)=smooth d n+multiplier d (n+1) • (cutoff (n+1)-cutoff n) from sum_range_succ ..,
      show tails d 1 (n+1)=tails d 1 n+decrement d n • (cutoff n-endpoint) from sum_Ico_succ_top hn _]
    rw [add_sub_right_comm,ih,decrement,sub_smul,smul_sub,smul_sub,smul_sub,smul_sub]
    abel

lemma block {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (h : ∀ k N : ℕ,level k ≤ N → ‖cutoff N-endpoint‖ ≤ D*(1/2:ℝ)^k) (k : ℕ) :
    ‖tails d (level k) (level (k+1))‖ ≤ D*(1/2:ℝ)^k*(d*log radix) := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ Ico (level k) (level (k+1)),decrement d n*(D*(1/2:ℝ)^k) := by
      apply sum_le_sum
      intro n hn
      have p := (level_pos k).trans_le (mem_Ico.mp hn).1
      rw [norm_smul,Real.norm_of_nonneg (dec_nn hd p)]
      exact mul_le_mul_of_nonneg_left (h k n (mem_Ico.mp hn).1) (dec_nn hd p)
    _ ≤ _ := by
      rw [←sum_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (block_cost hd k) (mul_nonneg hD (by positivity))

lemma total {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (h : ∀ k N : ℕ,level k ≤ N → ‖cutoff N-endpoint‖ ≤ D*(1/2:ℝ)^k) (k : ℕ) :
    ‖tails d 1 (level k)‖ ≤ (∑ i ∈ range k,(1/2:ℝ)^i)*(D*(d*log radix)) := by
  induction k with
  | zero => simp [level,tails]
  | succ k ih =>
    have E : tails d 1 (level (k+1))=tails d 1 (level k)+tails d (level k) (level (k+1)) :=
      (sum_Ico_consecutive _ (level_pos k) (level_mono k)).symm
    rw [E,sum_range_succ,add_mul]
    exact (norm_add_le ..).trans (add_le_add ih ((block hd hD h k).trans_eq (by ring)))

theorem linear : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (hd : 0 < d), ‖gap hd‖ ≤ C*d := by
  obtain ⟨D,hD,H⟩ := geometric
  have L : 0 < log (radix:ℝ) := log_pos (by exact_mod_cast radix_big)
  refine ⟨2*D*log radix,by positivity,?_⟩
  intro d hd
  have bound (k : ℕ) : ‖smooth d (level k)-endpoint‖ ≤
      D*(1/2:ℝ)^k+(2*D*log radix)*d := by
    rw [summation d (level_pos k)]
    apply (norm_add_le ..).trans
    apply add_le_add
    · rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ multiplier d (level k) by unfold multiplier;positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ThetaHardyEndpointBlocks.bound hd.le (level_pos k))).trans (H k _ le_rfl)
    · have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum (range k) (fun i _ => by positivity)
      rw [(hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).tsum_eq] at g
      norm_num at g
      exact (total hd.le hD.le H k).trans ((mul_le_mul_of_nonneg_right g (show 0 ≤ D*(d*log radix) by positivity)).trans_eq (by ring))
  have left := (((to_mark hd).comp level_top).sub_const endpoint).norm
  have right := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul D).add_const ((2*D*log radix)*d)
  exact le_of_tendsto_of_tendsto' left (by simpa using right) bound

#print axioms summation
#print axioms linear
end Arxiv.«2501.03234».ThetaHardyMellinRate
