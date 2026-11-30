import CunninghamJonesIntrinsicDegreeDensity
import CunninghamJonesNearSquareCutoff

/-! A single density-one set of odd degrees reaches every fixed power below the square of log₂(t). -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem near_square_jones_degrees :
    ∃ G : ℕ→Prop, (∀ j,G j → Odd j) ∧
      Tendsto (fun X : ℕ => (((oddParameters X).filter G).card:ℝ)/(oddParameters X).card) atTop (𝓝 1) ∧
      Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ∀ j : ℕ,G j →
        j≤nearSquareCutoff (Nat.log 2 t) →
        Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)))).card:ℝ)/
          (oddParameters T).card) atTop (𝓝 1) ∧
      ∀ s : ℝ, s<2 → Tendsto (fun T : ℕ => (((oddParameters T).filter (stableCompositePower s G)).card:ℝ)/
        (oddParameters T).card) atTop (𝓝 1) := by
  refine ⟨nearSquareDegree,fun j hj => hj.1,near_square_degree_density,stable_at_near_square,?_⟩
  intro s sub
  apply promote_parameter_density stable_at_near_square
  filter_upwards [log_two_tendsto.eventually (cutoff_covers_subsquare sub)] with t cap
  intro stable j good small
  exact stable j good (cap j small)

#print axioms near_square_jones_degrees
end
end CunninghamChain.JonesFactorCounting
