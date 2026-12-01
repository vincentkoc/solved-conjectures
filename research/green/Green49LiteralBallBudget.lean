import Green49PartialCosetMaximum

/-! # The exact partial-cover maximum with the subgroup-size cap in Green 49 -/

open Finset
open scoped Classical Pointwise

namespace Green49LiteralBallBudget

open Green49CosetInformationSets Green49BallCoordinateSections Green49PartialCosetMaximum
open Green49BallWeightProfile

/-- The radius-zero word ensures that all literal ball budgets are nonempty. -/
theorem ball_pos (n r : ℕ) : 0 < (ball n r).card := by
  apply card_pos.mpr
  exact ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [weight]⟩⟩

/-- The full dimension permitted by the original subgroup-size inequality. -/
def allowedRank (n r : ℕ) := Nat.log 2 (ball n r).card

theorem rank_fits (n r : ℕ) : allowedRank n r ≤ n := by
  have le := card_le_univ (ball n r)
  have cap : (ball n r).card ≤ 2^n := by simpa [Fintype.card_pi] using le
  have pow := Nat.pow_log_le_self 2 (ball_pos n r).ne'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (pow.trans cap)

/-- Exact maximum with `Nat.card W ≤ #A`, as in the pinned declaration. -/
theorem exact_budget (n r m : ℕ) :
    let d := allowedRank n r
    (∀ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)), Nat.card W ≤ (ball n r).card →
      T.card ≤ m → hits W T r ≤ profile d (n-d) r m) ∧
    (∃ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)), Nat.card W ≤ (ball n r).card ∧
      T.card ≤ m ∧ hits W T r = profile d (n-d) r m) := by
  dsimp only
  have order (W : Submodule F (𝔽₂ n)) : Nat.card W = 2^Module.finrank F W := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  constructor
  · intro W T small budget
    rw [order] at small
    have dim := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ball_pos n r).ne').2 small
    exact rank_budget (rank_fits n r) W T dim r m budget
  · obtain ⟨W,T,dim,size,eq⟩ := attain (rank_fits n r) m
    refine ⟨W,T,?_,size,eq r⟩
    rw [order, dim]
    exact Nat.pow_log_le_self 2 (ball_pos n r).ne'

end Green49LiteralBallBudget

#print axioms Green49LiteralBallBudget.rank_fits
#print axioms Green49LiteralBallBudget.exact_budget
