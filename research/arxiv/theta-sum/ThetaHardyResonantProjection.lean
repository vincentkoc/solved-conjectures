import ThetaHardyResonantWeights
import ThetaHardyTransitionCutoff

/-! Identification of a finite product cutoff, including its fractional boundary layer at critical spacing. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyResonantProjection
open ThetaHardyBinomialWeights ThetaHardyBinomialCutoffs ThetaHardyHyperbolicEndpoint ThetaHardyEndpointRows
open ThetaHardyResonantWeights

def transition (m : ℕ) (v : ℝ) := cutoff m+(1-exp (-v)) • (cutoff (m+1)-cutoff m)

lemma telescope (N : ℕ) : (∑ i∈range N,(cutoff (i+1)-cutoff i))=cutoff N := by
  induction N with
  | zero => simp [cutoff,ThetaHardyEndpointRows.sections]
  | succ N ih => rw [sum_range_succ,ih];abel

lemma low {d : ℕ → ℝ} {M : ℕ}
    (h : ∀ i∈range M,Tendsto (fun k => weight k (d k) (i+1)) atTop (𝓝 1)) :
    Tendsto (fun k => ThetaHardyBinomialCutoffs.sections k (d k) M) atTop (𝓝 (cutoff M)) := by
  have H := tendsto_finsetSum (range M) (fun i hi => (h i hi).smul_const (cutoff (i+1)-cutoff i))
  simp only [one_smul,telescope] at H
  exact H

lemma transfer {d : ℕ → ℝ} (hd : ∀ k,0<d k) {M : ℕ} (hm : 0<M) {Y : H}
    (h : Tendsto (fun k => ThetaHardyBinomialCutoffs.sections k (d k) M) atTop (𝓝 Y))
    (z : Tendsto (fun k => weight k (d k) (M+1)) atTop (𝓝 0)) :
    Tendsto (fun k => predictor k (hd k)) atTop (𝓝 Y) := by
  obtain ⟨A,_,B⟩ := ThetaHardyTransitionCutoff.bound
  have Z : Tendsto (fun k => predictor k (hd k)-ThetaHardyBinomialCutoffs.sections k (d k) M) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => B k (hd k) hm) (by simpa only [mul_zero] using z.const_mul A)
  simpa only [sub_add_cancel,zero_add] using Z.add h

theorem resonant {d : ℕ → ℝ} (hd : ∀ k,0<d k) (D : Tendsto d atTop atTop) (m : ℕ)
    {v : ℝ} (hv : 0<v) (L : Tendsto (fun k => mass k (d k) (m+1)) atTop (𝓝 v)) :
    Tendsto (fun k => predictor k (hd k)) atTop (𝓝 (transition m v)) := by
  have A : Tendsto (fun k => ThetaHardyBinomialCutoffs.sections k (d k) m) atTop (𝓝 (cutoff m)) := by
    apply low
    intro i hi
    exact below hd D (Nat.succ_pos i) (by have := mem_range.mp hi;omega) hv L
  have B := (boundary L).smul_const (cutoff (m+1)-cutoff m)
  apply transfer hd (M:=m+1) (Nat.succ_pos _) _ (above hd D (Nat.succ_pos _) (Nat.lt_succ_self _) L)
  apply (A.add B).congr'
  filter_upwards with k
  exact (sum_range_succ ..).symm

#print axioms transfer
#print axioms resonant
end Arxiv.«2501.03234».ThetaHardyResonantProjection
