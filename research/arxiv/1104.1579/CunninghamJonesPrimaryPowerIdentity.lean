import CunninghamJonesLocalPrimaryReduction

/-! A monic local irreducible has one binary primary power, with its full ambient multiplicity
when the complementary factor has coprime reduction. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem primary_power_identity {A B : DyadicPolynomial} (am : A.Monic) (bm : B.Monic)
    (ai : Irreducible (A.map embedTwo)) (bounded : ∀ z∈(A.map closureMap).roots,‖z‖≤1)
    {g : Binary} (gi : Irreducible g) (gm : g.Monic) (div : g∣A.map PadicInt.toZMod)
    (cop : IsCoprime (A.map PadicInt.toZMod) (B.map PadicInt.toZMod)) :
    A.map PadicInt.toZMod=g^((normalizedFactors ((A*B).map PadicInt.toZMod)).count g) := by
  classical
  let S := normalizedFactors (A.map PadicInt.toZMod)
  have same : ∀ h∈S,h=g := by
    intro h hh
    obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff (am.map _).ne_zero).mp hh
    exact primary_residue_unique am ai bounded hi gi hm gm hd div
  have pp : S.prod=A.map PadicInt.toZMod := by
    simpa only [(am.map PadicInt.toZMod).leadingCoeff,C_1,one_mul] using
      leadingCoeff_mul_prod_normalizedFactors (A.map PadicInt.toZMod)
  have countA : S.count g=S.card := Multiset.count_eq_card.mpr (fun h hh => (same h hh).symm)
  have countB : (normalizedFactors (B.map PadicInt.toZMod)).count g=0 := by
    apply Multiset.count_eq_zero.mpr
    intro hg
    have sub := ((Polynomial.mem_normalizedFactors_iff (bm.map _).ne_zero).mp hg).2.2
    exact gi.not_isUnit (cop.isUnit_of_dvd' div sub)
  rw [Polynomial.map_mul,normalizedFactors_mul (am.map _).ne_zero (bm.map _).ne_zero,
    Multiset.count_add,countB,Nat.add_zero]
  change A.map PadicInt.toZMod=g^(S.count g)
  rw [countA,←Multiset.prod_replicate,←Multiset.eq_replicate_card.mpr same,pp]

#print axioms primary_power_identity
end
end CunninghamChain.JonesFactorCounting
