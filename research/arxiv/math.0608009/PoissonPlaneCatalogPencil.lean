import PoissonPlanePencil

/-! A reduction of the pinned dimension-one Poisson conjecture to an explicit pencil condition. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

def PowerPencil (φ : Plane K →ₐ[K] Plane K) : Prop :=
  ∀ s t : K, s ≠ 0 ∨ t ≠ 0 →
    let F := coords (φ (combination s t))
    1 < F.natDegree ∧ ∃ (q : ℕ) (c : K) (T : K[X]),
      q.Prime ∧ q ∣ F.natDegree ∧ c ≠ 0 ∧ F.leadingCoeff = C c * T^q

theorem original_pencil_iff :
    (type_of% (@poisson_conjecture.variants.dimension_one K _ _)) ↔
    ∀ φ : Plane K →ₐ[K] Plane K, IsPoissonEndomorphism φ → PowerPencil φ → Function.Bijective φ := by
  constructor
  · intro H φ hp _
    exact H φ hp
  · intro H φ hp
    by_contra bad
    exact bad (H φ hp (pencil_counterexample φ hp bad))

theorem pencil_linear_inverse (φ : Plane K →ₐ[K] Plane K) (h : IsPoissonEndomorphism φ)
    (s t : K) (nonzero : s ≠ 0 ∨ t ≠ 0)
    (linear : (coords (φ (combination s t))).natDegree ≤ 1) : Function.Bijective φ := by
  by_contra bad
  exact (Nat.not_lt_of_ge linear) (pencil_counterexample φ h bad s t nonzero).1

#print axioms Arxiv.«math.0608009».LeadingCoordinates.original_pencil_iff
#print axioms Arxiv.«math.0608009».LeadingCoordinates.pencil_linear_inverse

end Arxiv.«math.0608009».LeadingCoordinates
