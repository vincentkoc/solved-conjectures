import ThetaHardyMovingCutoff
import ThetaHardyDegreeSpacing

/-! The spacing-to-log-order criterion is sufficient with no monotonicity or growth assumptions on the schedule. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyLatticeConsistency
open ThetaHardyDegreeSpacing ThetaHardyMovingCutoff ThetaHardyBinomialCutoffs ThetaHardyBinomialWeights
open ThetaHardyEndpointDenominators ThetaHardyEndpointPowerSaving

theorem finite : ∃ D : ℝ,0<D ∧ ∀ {d : ℝ} (hd : 0<d) {k M : ℕ},0<k → 0<M →
    2*spacing k d*log M≤1 → ‖predictor k hd-endpoint‖≤D*(4*spacing k d*log M+(M:ℝ)^(-saving)) := by
  obtain ⟨D,hD,H⟩ := ThetaHardyMovingCutoff.bound
  refine ⟨D,hD,?_⟩
  intro d hd k M hk hm h
  exact (H hd hk hm).trans (mul_le_mul_of_nonneg_left (add_le_add (layer hk hm hd h) le_rfl) hD.le)

theorem suffices_for_recovery {ι : Type*} {l : Filter ι} {k : ι → ℕ} {d : ι → ℝ}
    (hd : ∀ i,0<d i) (hk : ∀ i,0<k i) (h : Tendsto (fun i => spacing (k i) (d i)) l (𝓝 0)) :
    Tendsto (fun i => predictor (k i) (hd i)) l (𝓝 endpoint) := by
  obtain ⟨D,hD,H⟩ := finite
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have z := ((tendsto_rpow_neg_atTop saving_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul D
  rw [mul_zero] at z
  obtain ⟨M,hM,v⟩ := ((eventually_gt_atTop 0).and (z.eventually_lt_const (half_pos he))).exists
  have A := (h.const_mul 2).mul_const (log M)
  have B := ((h.const_mul 4).mul_const (log M)).const_mul D
  simp only [mul_zero,zero_mul] at A B
  filter_upwards [A.eventually_lt_const zero_lt_one,B.eventually_lt_const (half_pos he)] with i hc hb
  rw [dist_eq_norm]
  apply (H (hd i) (hk i) hM hc.le).trans_lt
  dsimp only [Function.comp_apply] at v
  linarith only [hb,v]

#print axioms finite
#print axioms suffices_for_recovery
end Arxiv.«2501.03234».ThetaHardyLatticeConsistency
