import Green51StarWeightedBudget
import Green51SixPointRank

/-! # Odd girth and four-colouring from the private-star bound -/

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51MatchingDeficits

theorem rank_four {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0 < g) (rank : 542 * Module.finrank F G + 1301 < 818 * g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r) = 0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  rcases colour_or_blocks D g positive girth with avoid | ⟨m,w,Z,Q,gm,dim,lower,incl,grow⟩
  · exact avoid
  · have bound := matching_excess Z Q incl grow
    have supply := (excess_controls_shared Z Q incl grow).1
    simp only [Fintype.card_fin] at bound supply
    omega

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.rank_four
