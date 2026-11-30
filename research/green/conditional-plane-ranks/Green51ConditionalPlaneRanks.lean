import Green51ConditionalAffineRankLimit
import Green51PhysicalRankEvent
import Green51BinaryRankLimitBounds

/-! # The conditional hyperplane probability at a fixed excess of omissions -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Filter
open scoped Classical Topology Pointwise

theorem positive_event (b : ℕ) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=levelCount b n) :
    ∀ᶠ n : ℕ in atTop,0< tracking n (p n) (fun D => D.card=levelCount b n) := by
  have big : ∀ᶠ n : ℕ in atTop,2≤ levelCount b n := Filter.Eventually.of_forall fun n => by
    dsimp [levelCount]; omega
  exact (uniform_levels _ p (level_polynomial b) big valid mean 1 zero_lt_one).mono fun _ h => h.1

theorem original (b : ℕ) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=levelCount b n) :
    Tendsto (fun n => physicalPlane n (levelCount b n) (p n)) atTop (𝓝 (1-rankLimit b)) := by
  apply ((tendsto_const_nhds (x:=(1:ℝ))).sub (full_rank_limit b p valid mean)).congr'
  filter_upwards [positive_event b p valid mean] with n pos
  exact ((source_event n (levelCount b n) (p n)).trans (conditional_complement enclosed pos)).symm

theorem calibrated (b : ℕ) :
    ∃ p : ℕ → ℝ,(∀ n,p n∈Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=levelCount b n) ∧
      Tendsto (fun n => physicalPlane n (levelCount b n) (p n)) atTop (𝓝 (1-rankLimit b)) := by
  obtain ⟨p,v,m⟩ := parameters (levelCount b) (level_polynomial b)
  exact ⟨p,v,m,original b p (Filter.Eventually.of_forall v) m⟩

theorem completion_bounds (b : ℕ) :
    (1/2:ℝ)^(b+1)≤1-rankLimit b ∧ 1-rankLimit b<1 ∧ 1-rankLimit b≤(1/2:ℝ)^b := by
  obtain ⟨l,h⟩ := first_factor_bounds b
  exact ⟨l,by linarith [product_pos b],h⟩

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.original
#print axioms Green51ConditionalPlaneRanks.calibrated
#print axioms Green51ConditionalPlaneRanks.positive_event
#print axioms Green51ConditionalPlaneRanks.completion_bounds
