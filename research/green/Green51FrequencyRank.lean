import Green51SharedMatchingFrequency
import Green51MatchingPrivateCharge
import Green51SixPointRank

/-! # Odd girth from matching assignment frequencies -/

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51MatchingFrequency
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Each additional coordinate above three per block can support at most sixteen blocks. -/
theorem matching_excess (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : Fintype.card ι ≤ 16 * (Z.card - 3 * Fintype.card ι) := by
  have a := private_charge Z Q sub grow
  have b := shared_frequency Z Q sub grow
  omega

theorem rank_four {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (large : 0<g) (rank : 390 * Module.finrank F G + 929 < 586 * g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r)=0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  rcases colour_or_blocks D g large girth with avoid|⟨m, w, Z, Q, gm, dim, lower, incl, grow⟩
  · exact avoid
  · have bound := matching_excess Z Q incl grow
    have supply := (excess_controls_shared Z Q incl grow).1
    simp only [Fintype.card_fin] at bound supply
    omega

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.matching_excess
#print axioms Green51MatchingFrequency.rank_four
