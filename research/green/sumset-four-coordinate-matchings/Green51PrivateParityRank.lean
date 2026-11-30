import Green51FourPrivatePenalty
import Green51SixPointRank

/-! # A rank obstruction from the four-coordinate parity penalty -/

open scoped Pointwise

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51MatchingParityExtremum

theorem rank_four {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0< g) (rank : 102*Module.finrank F G+245<154*g)
    (girth : ∀ R⊆D, Odd R.card → (∑ r∈R,r)=0 → g≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x∈D, f x ≠ 0 := by
  rcases colour_or_blocks D g positive girth with avoid | ⟨m,w,Z,Q,gm,dim,lower,incl,grow⟩
  · exact avoid
  · have cap := support_bound Z Q incl grow
    simp only [Fintype.card_fin] at cap
    omega

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.rank_four
