import ThetaHardySpacingBands

/-! In every open band the predictor tends to a fixed product cutoff. At a boundary only one layer can vary. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardySpacingProfiles
open ThetaHardySpacingBands ThetaHardyResonantProjection ThetaHardyBinomialWeights ThetaHardyDegreeSpacing
open ThetaHardyBinomialCutoffs ThetaHardyHyperbolicEndpoint

lemma positive_spacing {a : ℝ} {d : ℕ → ℝ} (hd : ∀ k,0<d k)
    (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a)) : 0≤a := by
  apply ge_of_tendsto h
  filter_upwards with k
  exact div_nonneg (hd k).le (log_nonneg (by linarith only [(Nat.cast_nonneg k : (0:ℝ)≤k)] : 1≤(k:ℝ)+1))

lemma initial {a : ℝ} {d : ℕ → ℝ} (hd : ∀ k,0<d k)
    (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a)) {M : ℕ}
    (lo : a*log M<1) :
    Tendsto (fun k => ThetaHardyBinomialCutoffs.sections k (d k) M) atTop (𝓝 (cutoff M)) := by
  apply low
  intro i hi
  apply (identifies hd h (Nat.succ_pos i)).1
  have lt : (↑(i+1):ℝ)≤M := by exact_mod_cast (mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity) lt) (positive_spacing hd h)).trans_lt lo

theorem band {a : ℝ} {d : ℕ → ℝ} (hd : ∀ k,0<d k)
    (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a)) {M : ℕ} (hm : 0<M)
    (lo : a*log M<1) (hi : 1<a*log (M+1:ℕ)) :
    Tendsto (fun k => predictor k (hd k)) atTop (𝓝 (cutoff M)) :=
  transfer hd hm (initial hd h lo) ((identifies hd h (Nat.succ_pos _)).2 hi)

theorem boundary_layer {d : ℕ → ℝ} (hd : ∀ k,0<d k) {m : ℕ} (hm : 0< m)
    (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 (1/log (m+1:ℕ)))) :
    Tendsto (fun k => predictor k (hd k)-
      (cutoff m+weight k (d k) (m+1) • (cutoff (m+1)-cutoff m))) atTop (𝓝 0) := by
  let a : ℝ := 1/log (m+1:ℕ)
  have mp : (0:ℝ)< m := Nat.cast_pos.mpr hm
  have lp := log_pos (show (1:ℝ)<↑(m+1) by exact_mod_cast (show 1< m+1 by omega))
  have lo : a*log m<1 := by
    rw [show a*log m=log m/log (m+1:ℕ) by dsimp [a];ring,div_lt_one lp]
    exact log_lt_log mp (by exact_mod_cast Nat.lt_succ_self m)
  have high : 1<a*log (m+1+1:ℕ) := by
    rw [show a*log (m+1+1:ℕ)=log (m+1+1:ℕ)/log (m+1:ℕ) by dsimp [a];ring,one_lt_div lp]
    exact log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self (m+1))
  have Z := (identifies hd h (Nat.succ_pos (m+1))).2 high
  obtain ⟨A,_,B⟩ := ThetaHardyTransitionCutoff.bound
  have R : Tendsto (fun k => predictor k (hd k)-ThetaHardyBinomialCutoffs.sections k (d k) (m+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => B k (hd k) (Nat.succ_pos m))
    simpa only [mul_zero] using Z.const_mul A
  have T := (initial hd h lo).sub_const (cutoff m)
  apply ((zero_add (0:ThetaHardyEndpointRows.H)) ▸ (sub_self (cutoff m) ▸ R.add T)).congr'
  filter_upwards with k
  rw [show ThetaHardyBinomialCutoffs.sections k (d k) (m+1)=ThetaHardyBinomialCutoffs.sections k (d k) m+
    weight k (d k) (m+1) • (cutoff (m+1)-cutoff m) from sum_range_succ ..]
  abel

#print axioms band
#print axioms boundary_layer
end Arxiv.«2501.03234».ThetaHardySpacingProfiles
