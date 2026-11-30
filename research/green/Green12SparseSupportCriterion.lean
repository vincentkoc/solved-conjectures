import Green12CanonicalProfileThreshold

/-! # Consequences for sparse sets and sets of small difference doubling -/

namespace Green12SparseSupportCriterion

open Finset Green12CanonicalProfileThreshold Green12CommonProfileMass
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

omit [Fintype G] in
theorem triples : (realized A).card ≤ A.card^3 := by
  have h := card_image_le (s:=univ) (f:=Green12CommonProfileMass.profile A)
  simpa [realized] using h

theorem of_card (h : A.card^5 ≤ (Fintype.card G)^3) : Bound A := by
  apply of_profile
  calc
    _ ≤ (A.card^3)^2 := Nat.pow_le_pow_left (triples A) _
    _ = A.card^5*A.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem of_doubling {K : ℕ} (small : (A-A).card ≤ K*A.card)
    (size : K^4*A.card^3 ≤ (Fintype.card G)^3) : Bound A := by
  apply of_difference
  calc
    _ ≤ (K*A.card)^4 := Nat.pow_le_pow_left small _
    _ = (K^4*A.card^3)*A.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ size

end Green12SparseSupportCriterion

#print axioms Green12SparseSupportCriterion.triples
#print axioms Green12SparseSupportCriterion.of_card
#print axioms Green12SparseSupportCriterion.of_doubling
