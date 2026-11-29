import ThetaHardyFlipTerms

/-! The rescaled non-leading contribution to a prime flip is uniformly bounded. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyFlipMass
open ThetaHardyFlipTerms ThetaHardyPowerFunction ThetaQuadraticHardySign ThetaSignedExtremeSpectrum
open ThetaHardyPowerTail ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection ThetaHardyMellinApproximation

lemma nonneg (d : ℝ) (z : ℕ×ℕ) : 0 ≤ massTerm d z := by
  unfold massTerm
  split_ifs
  · exact rpow_nonneg (weight_nonneg _) _
  · rfl

lemma summable {d : ℝ} (hd : 0<d) : Summable (massTerm d) := by
  apply Summable.of_norm_bounded (summable_weights hd)
  intro z
  rw [Real.norm_of_nonneg (nonneg _ _)]
  unfold massTerm
  split_ifs
  · rfl
  · exact rpow_nonneg (weight_nonneg _) _

lemma mass_bound {d : ℝ} (hd : 1≤d) : (∑' z, massTerm d z)≤25/16 := by
  have h := (summable (show 0<d by linarith)).hasSum.comp window_limit
  apply le_of_tendsto' h
  intro H
  change (∑ z ∈ window H, massTerm d z) ≤ _
  unfold massTerm
  rw [← sum_filter,cut]
  apply (sum_le_sum _).trans (all_squares H)
  intro z hz
  rw [← rpow_two]
  exact rpow_le_rpow_of_exponent_ge_of_imp (weight_nonneg _) (weight_le_one hz) (by linarith) (by intros;linarith)

lemma mass_first (d : ℝ) : massTerm d anchor=1 := by simp [massTerm,primitive,anchor,weight]

def rest (f : ℕ×ℕ → ℝ) (z : ℕ×ℕ) := if z=anchor then 0 else f z

lemma summable_rest {f : ℕ×ℕ → ℝ} (h : Summable f) : Summable (rest f) := by
  apply (h.indicator {anchor}ᶜ).congr
  intro z
  by_cases hz : z=anchor <;> simp [rest,hz]

lemma tail_bound {d : ℝ} (hd : 1≤d) : (∑' z,rest (massTerm d) z)≤9/16 := by
  have h := (summable (show 0<d by linarith)).tsum_eq_add_tsum_ite anchor
  rw [mass_first] at h
  change (∑' z, massTerm d z)=1+∑' z, rest (massTerm d) z at h
  linarith only [h,mass_bound hd]

#print axioms mass_bound
#print axioms tail_bound
end Arxiv.«2501.03234».ThetaHardyFlipMass
