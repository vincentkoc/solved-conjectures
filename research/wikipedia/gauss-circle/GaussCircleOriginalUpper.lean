import GaussCirclePointwiseScale
import FormalConjectures.Wikipedia.GaussCircleProblem
/-! Transfer estimates for the original disk count in the pinned Gauss circle problem. -/
noncomputable section
open MeasureTheory Real Filter Asymptotics
open scoped Topology
namespace GaussCircleProblem.DiskSmoothing
open GaussianBracket

theorem original_of_smoothed_count {D : ℝ} (nonneg : 0 ≤ D)
    (mono : Monotone (fun r => (N r:ℝ)))
    (base : ∀ δ : ℝ,0 < δ → δ ≤ 1 → Integrable (weight δ) ∧ (∫ u,weight δ u)=1 ∧
      ∀ R : ℝ,Integrable fun u => weight δ u*(N (R+u):ℝ))
    (smoothed : ∀ (m : ℕ) (δ R : ℝ),1 ≤ m → 0 < δ → δ ≤ 1 → δ^2*(m:ℝ)^2=4 → 2 ≤ R →
      |average δ (fun t => (N t:ℝ)) R-π*R^2| ≤ D+52*√R*√(m:ℝ)) :
    E =O[atTop] (fun R : ℝ => R^(2/3:ℝ)) :=
  pointwise mono nonneg base smoothed

theorem source_target : (type_of% @GaussCircleProblem.error_isBigO) ↔
    ∃ (o : ℝ → ℝ) (_ : Tendsto o atTop (𝓝 0)),E =O[atTop] (fun R : ℝ => R^(1/2+o R)) := Iff.rfl

#print axioms GaussCircleProblem.DiskSmoothing.original_of_smoothed_count
#print axioms GaussCircleProblem.DiskSmoothing.source_target
end GaussCircleProblem.DiskSmoothing
