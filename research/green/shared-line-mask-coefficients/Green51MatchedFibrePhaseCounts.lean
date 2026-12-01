import Green51RootedLineWitnesses

/-! # Counting collisions within the target line -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K]

noncomputable def matchedMoves (A B : Finset K) (z : K) : Finset (Kˣ × (Q → K)) :=
  (univ.filter fun s : Kˣ => ∃ b ∈ (A-A) ∪ (B-B),(s : K)*b=z) ×ˢ univ

theorem matched_budget (A B : Finset K) {z : K} (nz : z≠0) :
    (matchedMoves (Q := Q) A B z).card ≤ ((A-A).card+(B-B).card)*Fintype.card (Q → K) := by
  rw [matchedMoves,card_product,card_univ]
  exact Nat.mul_le_mul_right _ ((unit_events _ nz).trans (card_union_le _ _))

end Green51SharedLines

#print axioms Green51SharedLines.matched_budget
