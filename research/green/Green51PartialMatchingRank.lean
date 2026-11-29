import Green51PartialMatchingBudget
import Green51MatchingPrivateCharge
import Green51SixPointRank

/-! # Odd girth and four-colouring from partial matchings -/

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51PartialMatchings
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem matching_excess (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : Fintype.card ι ≤ 8 * (Z.card - 3 * Fintype.card ι) := by
  have privateBound := Green51MatchingFrequency.private_charge Z Q sub grow
  have sharedBound := shared_budget Z Q sub grow
  have supply := (excess_controls_shared Z Q sub grow).1
  omega

theorem rank_four {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0 < g) (rank : 198 * Module.finrank F G + 473 < 298 * g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r) = 0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  rcases colour_or_blocks D g positive girth with avoid | ⟨m,w,Z,Q,gm,dim,lower,incl,grow⟩
  · exact avoid
  · have bound := matching_excess Z Q incl grow
    have supply := (excess_controls_shared Z Q incl grow).1
    simp only [Fintype.card_fin] at bound supply
    omega

end Green51PartialMatchings
#print axioms Green51PartialMatchings.matching_excess
#print axioms Green51PartialMatchings.rank_four
