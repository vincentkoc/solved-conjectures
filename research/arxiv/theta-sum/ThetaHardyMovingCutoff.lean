import ThetaHardyFixedLatticeRate

/-! A bound uniform in spacing and degree splits the prediction error at a fixed product layer. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyMovingCutoff
open ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaHardyBinomialCutoffs
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators ThetaHardyEndpointPowerSaving

lemma block {d B : ℝ} (hd : 0<d) {a b k : ℕ} (ha : 0<a) (hab : a≤b)
    (h : ∀ n∈Ico a b,‖cutoff n-endpoint‖≤B) :
    ‖tails k d a b‖≤(weight k d a-weight k d b)*B := by
  unfold tails
  apply (norm_sum_le ..).trans
  rw [←telescopes k d hab,sum_mul]
  apply sum_le_sum
  intro n hn
  have v := step_nonneg hd.le (ha.trans_le (mem_Ico.mp hn).1) k
  rw [norm_smul,Real.norm_of_nonneg v]
  exact mul_le_mul_of_nonneg_left (h n hn) v

theorem bound : ∃ D : ℝ,0<D ∧ ∀ {d : ℝ} (hd : 0<d) {k M : ℕ},0<k → 0<M →
    ‖predictor k hd-endpoint‖≤D*((loss d M)^k+(M:ℝ)^(-saving)) := by
  obtain ⟨D,hD,H⟩ := power_saving
  refine ⟨D,hD,?_⟩
  intro d hd k M hk hM
  have fin (N : ℕ) (hN : M≤N) :
      ‖sections k d N-endpoint‖≤‖cutoff N-endpoint‖+D*((loss d M)^k+(M:ℝ)^(-saving)) := by
    have NN := hM.trans_le hN
    have low := block (k:=k) hd (a:=1) (by decide) hM (B:=D) (fun n hn =>
      (H n (mem_Ico.mp hn).1).trans (mul_le_of_le_one_right hD.le
        (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (mem_Ico.mp hn).1) (neg_nonpos.mpr saving_pos.le))))
    have high := block (k:=k) hd hM hN (B:=D*(M:ℝ)^(-saving)) (fun n hn =>
      (H n (hM.trans_le (mem_Ico.mp hn).1)).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr hM) (by exact_mod_cast (mem_Ico.mp hn).1) (neg_nonpos.mpr saving_pos.le)) hD.le))
    have wh : weight k d M-weight k d N≤1 := by linarith only [(bounded hd.le hM k).2,(bounded hd.le NN k).1]
    have wh' := mul_le_of_le_one_left (mul_nonneg hD.le (rpow_nonneg (Nat.cast_nonneg M) (-saving))) wh
    have wl : weight k d 1-weight k d M=(loss d M)^k := by
      simp [weight,loss,ThetaHardyEndpointWeights.multiplier,zero_pow hk.ne']
    have eq : tails k d 1 N=tails k d 1 M+tails k d M N := by
      unfold tails; exact (sum_Ico_consecutive _ hM hN).symm
    rw [summation hk d NN,eq]
    have top : ‖weight k d N • (cutoff N-endpoint)‖≤‖cutoff N-endpoint‖ := by
      rw [norm_smul,Real.norm_of_nonneg (bounded hd.le NN k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (bounded hd.le NN k).2
    rw [wl] at low
    apply (norm_add_le ..).trans
    apply add_le_add top
    apply (norm_add_le ..).trans
    linarith only [low,high,wh']
  have left := ((converges k hd).sub_const endpoint).norm
  have right := ((ThetaHardyHyperbolicEndpoint.limit.sub_const endpoint).norm).add_const
    (D*((loss d M)^k+(M:ℝ)^(-saving)))
  simpa only [sub_self,norm_zero,zero_add] using le_of_tendsto_of_tendsto left right
    ((eventually_ge_atTop M).mono fin)

#print axioms bound
end Arxiv.«2501.03234».ThetaHardyMovingCutoff
