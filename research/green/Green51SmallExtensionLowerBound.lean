import Green51SmallOrbitModels
import Green51SmallGreedy
import Green51AffineMatchings

/-! # One-point extension bounds from sums of three, five, or fifteen labels -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions
open scoped Classical
namespace Green51Saturation
local notation "V" => Cube 11

/-- A union bound for insertions throughout the eleven-cube. -/
theorem degree_lower {A : Finset V} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) :
    2048≤(extensions A).card+A.card+A.card.choose 3+A.card.choose 5+A.card.choose 15 := by
  have h : (univ : Finset V)⊆(((extensions A ∪ A) ∪ sums A 3) ∪ sums A 5) ∪ sums A 15 := by
    intro x _
    by_cases a : x∈A
    · simp [a]
    by_cases b : x∈sums A 3
    · simp [b]
    by_cases c : x∈sums A 5
    · simp [c]
    by_cases d : x∈sums A 15
    · simp [d]
    have hit := (extension_iff large safe x).mpr ⟨a,b,c,d⟩
    simp [hit]
  have bound (B C : Finset V) := card_union_le B C
  have sum (j : ℕ) : (sums A j).card≤A.card.choose j := card_image_le.trans_eq (card_powersetCard j A)
  have n := card_le_card h
  rw [card_univ,show Fintype.card V=2048 by norm_num [Cube]] at n
  have n₁ := bound (extensions A) A
  have n₂ := bound (extensions A ∪ A) (sums A 3)
  have n₃ := bound ((extensions A ∪ A) ∪ sums A 3) (sums A 5)
  have n₄ := bound (((extensions A ∪ A) ∪ sums A 3) ∪ sums A 5) (sums A 15)
  have s₃ := sum 3
  have s₅ := sum 5
  have s₁ := sum 15
  omega

theorem at_least_462 {A : Finset V} (large : 5≤A.card) (small : A.card≤13)
    (safe : ¬∃p,FlatAt A p) : 462≤(extensions A).card := by
  have b := degree_lower large safe
  have t (j : ℕ) := Nat.choose_le_choose j small
  have x := t 3
  have y := t 5
  have z := t 15
  change A.card.choose 3≤286 at x
  change A.card.choose 5≤1287 at y
  change A.card.choose 15≤0 at z
  omega

end Green51Saturation
#print axioms Green51Saturation.at_least_462
