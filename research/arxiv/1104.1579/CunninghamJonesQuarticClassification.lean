import CunninghamJonesQuarticShiftGroups
import CunninghamJonesQuarticCyclotomic
import CunninghamJonesQuarticTwoGroups
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-! Classification on the integer-shift Jones family over the rationals. -/
namespace CunninghamChain.QuarticGalois
open Polynomial Module
noncomputable section

theorem twelve_klein : IsKleinFour (quartic (12:ℚ)).Gal := by
  obtain ⟨card,square⟩ := twelve_group
  let _ : Nontrivial (quartic (12:ℚ)).Gal := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [←Nat.card_eq_fintype_card,card];decide)
  refine ⟨card,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
  exact fun g hg => orderOf_eq_prime (square g) hg

/-- The three disjoint cases of the classification for positive integral shifts. -/
theorem positive_quartic_classification (m : ℕ) (hp : 0 < m) :
    let P := (jonesSumPolynomial m 4).map (Int.castRingHom ℚ)
    (m=1 ∧ IsCyclic P.Gal ∧ Nat.card P.Gal=4) ∨
    (m=12 ∧ IsKleinFour P.Gal) ∨
    (m≠1 ∧ m≠12 ∧ finrank ℚ P.SplittingField=24 ∧ allRootPermutations P) := by
  by_cases h : m=1
  · subst m;left;rw [quartic_eq_jones];exact ⟨rfl,one_group⟩
  by_cases k : m=12
  · subst m;right;left;rw [quartic_eq_jones];exact ⟨rfl,twelve_klein⟩
  exact Or.inr (Or.inr ⟨h,k,positive_shift_group hp h k⟩)

#print axioms twelve_klein
#print axioms positive_quartic_classification
end
end CunninghamChain.QuarticGalois
