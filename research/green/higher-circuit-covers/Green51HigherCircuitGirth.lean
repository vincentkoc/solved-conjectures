import Green51HigherSupportRank
import Green51ManyCircuitReadings

/-! # An odd-circuit rank condition for any fixed number of binary coordinates -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51HigherCircuitCovers

def overhead (k : ℕ) := k+1+cost k

theorem rank_bound {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g k : ℕ) (hg : 0< g) (hk : 2≤ k)
    (rank : (k+1)*Module.finrank F G+overhead k<(2*k+1)*g)
    (girth : ∀ R⊆D,Odd R.card → (∑ r∈R,r)=0 → g≤ R.card) :
    ∃ f : G →ₗ[F] (Fin k → F),∀ x∈D,f x≠0 := by
  by_contra no
  obtain ⟨C,Z,gl,dim,S,A,sc,az,cover,ct⟩ := obstruction_rows D g k hg (by omega) girth no
  have bound := support_bound C Z S A k hk sc az cover ct
  have capacity := Nat.mul_le_mul_left (k+1) dim
  have minimum := Nat.mul_le_mul_left (2*k+1) gl
  unfold overhead at rank
  nlinarith only [rank,bound,capacity,minimum]

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.rank_bound
