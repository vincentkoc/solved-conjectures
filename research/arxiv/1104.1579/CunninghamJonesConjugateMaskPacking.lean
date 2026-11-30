import CunninghamJonesDyadicConjugacy
import CunninghamJonesLogarithmicDegrees

/-! Count reducible specializations using subsets of the distinct dyadic irreducible factors. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial
open scoped Polynomial Classical

theorem local_mask_count_at_precision {j e : ℕ} (hj : 0<j)
    (good : ¬(2:ℤ)^e∣limitDiscriminant j) (T : ℕ) :
    (exceptional j T).card≤ initial j e+(Nat.log 2 T+1)*(8*(j+1))*(j+2)*2^(localFactors j).card := by
  let F (S : Finset ℚ_[2][X]) := (model j).roots.toFinset.filter (fun x => localPoly x∈S)
  let family := (localFactors j).powerset.image F
  have covers (t) (p : FactorPair t j) : p.mask e∈family := by
    apply mem_image.mpr
    refine ⟨p.localMask e,mem_powerset.mpr ?_,(localMask_recover p e).symm⟩
    rintro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  have bound := mask_family_count hj good T family covers
  have count : family.card≤2^(localFactors j).card := card_image_le.trans_eq (card_powerset _)
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)

theorem local_mask_count {j : ℕ} (hj : 0<j) (T : ℕ) :
    (exceptional j T).card≤64*(j+2)^3+(Nat.log 2 T+1)*(8*(j+1))*(j+2)*2^(localFactors j).card := by
  exact (local_mask_count_at_precision hj (sufficient_precision hj) T).trans
    (Nat.add_le_add_right (initial_bound j) _)

#print axioms local_mask_count_at_precision
#print axioms local_mask_count
end CunninghamChain.JonesFactorCounting
