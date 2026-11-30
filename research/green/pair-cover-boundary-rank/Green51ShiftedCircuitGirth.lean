import Green51AveragedPairCoverRank
import Green51ObstructedCircuitRows

/-! # A rank bound for binary sets with a long shortest odd circuit -/

open scoped Pointwise

open Finset Module Green53ParityThreshold Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51BoundaryRank

theorem rank_four {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : ℕ) (positive : 0< g) (rank : 3*Module.finrank F G+6<5*g)
    (girth : ∀ R⊆D,Odd R.card → (∑ r∈R,r)=0 → g≤ R.card) :
    ∃ f : G →ₗ[F] F × F,∀ x∈D,f x≠0 := by
  classical
  by_contra no
  obtain ⟨C,Z,gl,dim,S,A,sc,az,pr,ctr⟩ := obstruction_rows D g positive girth no
  have bound := pair_cover_budget C Z S A sc az pr ctr
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.rank_four
