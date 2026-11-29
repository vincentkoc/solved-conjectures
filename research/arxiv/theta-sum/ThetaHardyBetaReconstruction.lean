import ThetaHardyBetaEnvelope
import ThetaHardyRawExtrapolation
import ThetaHardyEndpointPowerSaving

/-! A single beta-product transfer for both the Haar L² norm and simultaneous pointwise recovery. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBetaReconstruction
open ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaHardyBinomialCutoffs ThetaHardyHyperbolicEndpoint
open ThetaHardyEndpointPowerSaving ThetaHardyEndpointDenominators ThetaHardyBetaEnvelope ThetaHardyBetaMass
open ThetaHardyRawExtrapolation ThetaHardyRawBinomial ThetaHardyProductIncrements ThetaHardyBinomialSamples ThetaProfiniteUnits

lemma transfer {d b C t : ℝ} (hd : 0<d) (hb : 0<b) (hC : 0≤C) {k : ℕ} (hk : 0<k) {f : ℕ → ℝ}
    (L : Tendsto f atTop (𝓝 t)) (H : ∀ N : ℕ,0<N → f N≤C*(N:ℝ)^(-b)+C*envelope k d b N) :
    t≤C*(2^b*mass k (b/d)) := by
  have R := (((tendsto_rpow_neg_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C).add_const
    (C*(2^b*mass k (b/d)))
  apply le_of_tendsto_of_tendsto L (by simpa only [mul_zero,zero_add] using R)
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (H N hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ThetaHardyBetaEnvelope.bound hb hd hk hn) hC))

theorem hilbert : ∃ C : ℝ,0<C ∧ ∀ (k : ℕ),0<k → ∀ (d : ℝ) (hd : 0<d),
    ‖predictor k hd-endpoint‖≤C*mass k (saving/d) := by
  obtain ⟨D,hD,H⟩ := power_saving
  refine ⟨D*2^saving,mul_pos hD (rpow_pos_of_pos (by norm_num) _),?_⟩
  intro k hk d hd
  rw [mul_assoc]
  apply transfer hd saving_pos hD.le hk (((converges k hd).sub_const endpoint).norm)
  intro N hn
  rw [summation hk d hn]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (bounded hd.le hn k).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bounded hd.le hn k).2).trans (H N hn)
  · unfold tails envelope
    apply (norm_sum_le ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n h
    have hp := (mem_Ico.mp h).1
    have sn := step_nonneg hd.le hp k
    rw [norm_smul,Real.norm_of_nonneg sn]
    exact (mul_le_mul_of_nonneg_left (H n hp) sn).trans_eq (by ring)

theorem scalar {b C : ℝ} (hb : 0<b) (hC : 0≤C) {x : G} {y : ℝ}
    (H : ∀ n : ℕ,0<n → |raw n x-y|≤C*(n:ℝ)^(-b)) {k : ℕ} (hk : 0<k) {d : ℝ} (hd : 0<d) :
    |model k d x-y|≤C*(2^b*mass k (b/d)) := by
  apply transfer hd hb hC hk (((ThetaHardyRawBinomial.limit k hd x).sub_const y).abs)
  intro N hn
  rw [by_parts hk d x y hn]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg (bounded hd.le hn k).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bounded hd.le hn k).2).trans (H N hn)
  · unfold ThetaHardyRawExtrapolation.segment envelope
    apply (abs_sum_le_sum_abs ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n h
    have hp := (mem_Ico.mp h).1
    have sn := step_nonneg hd.le hp k
    rw [abs_mul,abs_of_nonneg sn]
    exact (mul_le_mul_of_nonneg_left (H n hp) sn).trans_eq (by ring)

#print axioms hilbert
#print axioms scalar
end Arxiv.«2501.03234».ThetaHardyBetaReconstruction
