import CunninghamJonesDyadicConjugacy
import CunninghamJonesLogarithmicDegrees

/-! Count reducible specializations using subsets of the distinct dyadic irreducible factors. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial
open scoped Polynomial Classical

theorem local_mask_count {j : ℕ} (hj : 0<j) (T : ℕ) :
    (exceptional j T).card≤64*(j+2)^3+(Nat.log 2 T+1)*(8*(j+1))*(j+2)*2^(localFactors j).card := by
  let e := precision j
  let F (S : Finset ℚ_[2][X]) := (model j).roots.toFinset.filter (fun x => localPoly x∈S)
  let family := (localFactors j).powerset.image F
  have covers (t) (p : FactorPair t j) : p.mask e∈family := by
    apply mem_image.mpr
    refine ⟨p.localMask e,mem_powerset.mpr ?_,(localMask_recover p e).symm⟩
    rintro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  have bound := mask_family_count hj (sufficient_precision hj) T family covers
  have count : family.card≤2^(localFactors j).card := card_image_le.trans_eq (card_powerset _)
  exact bound.trans (Nat.add_le_add (initial_bound j) (Nat.mul_le_mul_left _ count))

#print axioms local_mask_count
end CunninghamChain.JonesFactorCounting
