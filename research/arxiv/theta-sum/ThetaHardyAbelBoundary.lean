import ThetaHardyEndpointWeights

/-! The centered Hardy powers approach the same L² endpoint as their unsmoothed reciprocal cutoffs. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyAbelBoundary
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaHardyEndpointDenominators
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointWeights

lemma zero_section (N : ℕ) : smooth 0 N=cutoff N := by
  simp only [smooth,multiplier,rpow_zero,one_smul,sum_range_sub]
  simp [cutoff,sections]

lemma finite_limit (N : ℕ) : Tendsto (fun d => smooth d N) (𝓝 0) (𝓝 (cutoff N)) := by
  rw [←zero_section N]
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.smul_const
  exact (continuousAt_const.rpow continuousAt_id (Or.inl (by positivity : (1/(↑(i+1):ℝ))≠0))).tendsto

lemma positive_suffix {d : ℝ} (hd : 0 ≤ d) (K : ℕ) {A : ℝ}
    (ha : ∀ j, ‖cutoff (K+j)-cutoff K‖ ≤ A) (j : ℕ) :
    ‖smooth d (K+j)-smooth d K‖ ≤ A := by
  let v i := cutoff (i+1)-cutoff i
  let w i := multiplier d (i+1)
  have hw (i : ℕ) : 0 ≤ w i := rpow_nonneg (by positivity) _
  have hm : Antitone w := by
    intro i l h
    apply rpow_le_rpow (by positivity : 0 ≤ 1/(↑(l+1):ℝ)) _ hd
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right h 1
  have bound : w K ≤ 1 := by
    apply Real.rpow_le_one (by positivity : 0 ≤ 1/(↑(K+1):ℝ)) _ hd
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos K)
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  apply (weighted_suffix v w hw hm K (D:=A) _ j).trans (mul_le_of_le_one_left hA bound)
  intro t
  simpa only [v,sum_range_sub,sub_sub_sub_cancel_right] using ha t

lemma residual_bound {d : ℝ} (hd : 0 < d) {K : ℕ} {A : ℝ}
    (ha : ∀ j, ‖cutoff (K+j)-cutoff K‖ ≤ A) : ‖markL2 hd-smooth d K‖ ≤ A := by
  apply le_of_tendsto (((to_mark hd).sub_const _).norm)
  filter_upwards [eventually_ge_atTop K] with J hJ
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hJ
  exact positive_suffix hd.le K ha j

theorem boundary {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ) (hd : 0 < d), d < δ → ‖markL2 hd-endpoint‖ < ε := by
  have hp : 0 < ε/4 := by linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp limit _ hp)
  have ka : ‖cutoff K-endpoint‖ < ε/4 := by simpa only [dist_eq_norm] using hK K le_rfl
  have a (j : ℕ) : ‖cutoff (K+j)-cutoff K‖ ≤ ε/2 := by
    have u := norm_sub_le_norm_sub_add_norm_sub (cutoff (K+j)) endpoint (cutoff K)
    rw [norm_sub_rev endpoint (cutoff K)] at u
    have v := hK (K+j) (Nat.le_add_right ..)
    rw [dist_eq_norm] at v
    linarith only [v,ka,u]
  obtain ⟨δ,hδ,J⟩ := Metric.tendsto_nhds_nhds.mp (finite_limit K) _ hp
  refine ⟨δ,hδ,fun d hd hl => ?_⟩
  have v := J (show dist d 0 < δ by simpa [Real.dist_eq,abs_of_pos hd] using hl)
  rw [dist_eq_norm] at v
  have L := residual_bound hd a
  have u := norm_sub_le_norm_sub_add_norm_sub (markL2 hd) (smooth d K) endpoint
  have w := norm_sub_le_norm_sub_add_norm_sub (smooth d K) (cutoff K) endpoint
  linarith only [L,ka,v,u,w]

#print axioms boundary
end Arxiv.«2501.03234».ThetaHardyAbelBoundary
