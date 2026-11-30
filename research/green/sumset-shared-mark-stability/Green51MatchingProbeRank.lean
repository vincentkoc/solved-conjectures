import Green51MatchingProbeSupport
import Green51SharpFourPrivateLoss
import Green51SixPointRank

/-! # Rank reduction for anchored matching trials -/

open scoped Pointwise

open Finset Green51SixBlocks Green53ParityThreshold
namespace Green51MatchingCycleProbes

theorem support_bound {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q) :
    177*Fintype.card ι ≤ 53*Z.card :=
  support_of_four Z Q sub grow (fun P A size incl expand => by
    linarith [Green51ExactFourMatchingLoss.four_private_optimum P size A incl expand])

theorem rank_bound {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0< g) (rank : 460*Module.finrank F G+1109<696*g)
    (girth : ∀ R⊆D, Odd R.card → (∑ r∈R,r)=0 → g≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x∈D, f x ≠ 0 := by
  rcases colour_or_blocks D g positive girth with avoid | ⟨m,w,Z,Q,gm,dim,lower,incl,grow⟩
  · exact avoid
  · have cap := support_bound Z Q incl grow
    simp only [Fintype.card_fin] at cap
    omega

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.support_bound
#print axioms Green51MatchingCycleProbes.rank_bound
