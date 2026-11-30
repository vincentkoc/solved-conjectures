import Green51RankLayerWeights

/-! # An inverse power bound for the probability of hitting every graph -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles
open scoped Classical

theorem empty_bound (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    ((univ.filter (fun a : Trial n r k => (witnesses graph a).card=0)).card:ℝ)/(Fintype.card (Trial n r k))≤
    (r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ)) := by
  apply missed_fraction (fun a : Trial n r k => (witnesses graph a).card) (expected_pos n k hr)
  · rw [sample_count,first_moment]
  · rw [sample_count,second_moment n k hr]
    have bound := rank_excess n k large
    have pos : 0≤ pop n r k*((clear r)^k)^2*family n r := by unfold pop family;positivity
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left bound pos
      _ = _ := by unfold family graphMean;ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.empty_bound
