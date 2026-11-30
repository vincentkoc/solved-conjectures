import Green51MixedPrivateBalance
import Green51SixPointRank

/-! # The odd-circuit rank obstruction from mixed matching plans -/

open scoped Pointwise

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51PrivateMatchingMixing

theorem rank_mixed {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0< g) (rank : 39*Module.finrank F G+94<59*g)
    (girth : ∀ R⊆D, Odd R.card → (∑ r∈R,r)=0 → g≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x∈D, f x ≠ 0 := by
  rcases colour_or_blocks D g positive girth with avoid | ⟨m,w,Z,Q,gm,dim,lower,incl,grow⟩
  · exact avoid
  · have cap := support_bound Z Q incl grow
    simp only [Fintype.card_fin] at cap
    omega

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.rank_mixed
