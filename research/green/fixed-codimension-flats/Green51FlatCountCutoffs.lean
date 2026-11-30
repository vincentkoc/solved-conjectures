import Green51IidFlatWindow
import Green51PuncturedSliceComparison
import Green51EventSliceProjection

/-! # Binomial count cutoffs from the finite graph estimates -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage
open scoped Classical

theorem mean_antitone (n : ℕ) {r : ℕ} (hr : 0< r) : Antitone (graphMean n r) := by
  intro k l le
  have h : clear r≤1 := by unfold clear; linarith [show 0≤1/(2:ℝ)^r by positivity]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (clear_pos hr).le h le) (by positivity)

theorem iid_count_bounds (n : ℕ) {r : ℕ} (hr : 0< r) (loCut hiCut : ℕ)
    (large : 1≤ graphMean n r loCut) {q : ℝ} (lo : 0≤ q) (hi : q≤1)
    (T : Finset (Cube (n+r))) :
    prob q T (fun D => D.card< loCut)-(r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r loCut)^(1/(r:ℝ))≤
      expect q T (fun D => ordered (n+r) r D.card) ∧
    expect q T (fun D => ordered (n+r) r D.card)≤
      prob q T (fun D => D.card< hiCut)+(2:ℝ)^(r*(r+1))*graphMean n r hiCut := by
  let low := (r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r loCut)^(1/(r:ℝ))
  let high := (2:ℝ)^(r*(r+1))*graphMean n r hiCut
  have hn : 0≤ high := by dsimp [high];exact mul_nonneg (by positivity) (expected_pos n _ hr).le
  have ln : 0≤ low := by dsimp [low];positivity
  have lower : prob q T (fun D => D.card< loCut) ≤
      expect q T (fun D => ordered (n+r) r D.card+low) := by
    apply avg_mono lo (sub_nonneg.mpr hi)
    intro D _
    by_cases h : D.card< loCut
    · rw [if_pos h]
      have m := mean_antitone n hr h.le
      have b := iid_lower n D.card hr (large.trans m)
      have pw := Real.rpow_le_rpow (expected_pos n _ hr).le m (show (0:ℝ)≤1/r by positivity)
      have frac := div_le_div_of_nonneg_left (show (0:ℝ)≤ r*2^(r*r) by positivity)
        (Real.rpow_pos_of_pos (expected_pos n _ hr) _) pw
      change 1≤ iid n r D.card+low
      dsimp [low]
      linarith
    · rw [if_neg h]
      exact add_nonneg (ordered_unit _ _ _).1 ln
  have upper : expect q T (fun D => ordered (n+r) r D.card) ≤
      expect q T (fun D => (if D.card< hiCut then (1:ℝ) else 0)+high) := by
    apply avg_mono lo (sub_nonneg.mpr hi)
    intro D _
    by_cases h : D.card< hiCut
    · rw [if_pos h]
      linarith [(ordered_unit (n+r) r D.card).2]
    · rw [if_neg h,zero_add]
      exact (iid_upper n r D.card).trans (mul_le_mul_of_nonneg_left (mean_antitone n hr (Nat.le_of_not_gt h)) (by positivity))
  rw [expect_add,expect_const] at lower upper
  have same : expect q T (fun D => if D.card< hiCut then (1:ℝ) else 0)=prob q T (fun D => D.card< hiCut) := by
    apply expect_congr_on
    intro D _
    by_cases h : D.card< hiCut <;> simp [h]
  rw [same] at upper
  exact ⟨by linarith,upper⟩

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.mean_antitone
#print axioms Green51FixedCodimensionFlats.iid_count_bounds
