import Green53DualSplitGaussian
import Green53AntipodalProfiles

/-! # Directional median formula at limiting row-change rates -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings Green53DirectionalPairs
open scoped Classical ENNReal
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem fixed_rates (m:ℕ→ℕ) (mg:Tendsto m atTop atTop)
    (b:(n:ℕ)→I→V (Fin (m n))≃ₗ[F]V (Fin (m n))) (c:(n:ℕ)→I→V (Fin (m n))) (y:(n:ℕ)→V (Fin (m n)))
    (free:∀ d,∀ᶠ n in atTop,frameRelations (b n) d)
    (u:I→ℝ) (lo:∀ i,0≤u i) (hi:∀ i,u i≤1)
    (conv:∀ i,Tendsto (fun n=>flippedRate (b n) (y n) i) atTop (𝓝 (u i))) :
    Tendsto (fun n=>medianFraction (b n) (c n) (y n)) atTop (𝓝 (∏ i,directionFactor (u i))) := by
  let s := groupMass u
  have g := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp mg)
  have en (k:I×Bool) : Tendsto (fun n=>(splitCount (b n) (y n) k:ℝ)/(Real.sqrt (m n))^2) atTop (𝓝 (s k)) := by
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases k with ⟨i,k⟩
    cases k
    · change Tendsto _ _ (𝓝 (1-u i))
      apply (tendsto_const_nhds.sub (conv i)).congr'
      filter_upwards [mg.eventually_gt_atTop 0] with n hn
      exact (complementary_rate hn _ _ _).symm
    · simpa only [flippedCount,s,groupMass,if_true,flippedRate] using conv i
  have law := split_gaussian b c y (fun n=>Real.sqrt (m n)) g free s en
  have z := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law (cone_frontier u lo hi)
  have realz := (ENNReal.tendsto_toReal (measure_ne_top (multivariateGaussian 0 (diagonal s)) (cone I))).comp z
  rw [←cone_mass u lo hi]
  apply realz.congr'
  filter_upwards [g.eventually_gt_atTop 0] with n hn
  exact frequency_eq (b n) (c n) (y n) hn
end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.fixed_rates
