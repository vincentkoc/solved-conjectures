import CunninghamJonesQuinticShiftDiscriminant
import CunninghamJonesActualDiscriminantDegree

/-! Every Jones quintic has discriminant five modulo eight. This
excludes all odd square relations; the established even-product
estimate then excludes every relation at all sufficiently late odd starts. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset Filter JonesDiscriminantRank
open scoped Classical
noncomputable section

theorem actual_delta (t k : ℕ) : actualDisc 5 t k=delta (jonesConstant (t+2*k):ℤ) := by
  let m := jonesConstant (t+2*k)
  have ne : (m:ℚ)≠1 := by
    have even : Even m := ⟨(2^(t+2*k)+1)/3,by dsimp [m,jonesConstant];omega⟩
    rintro eq
    have one : m=1 := by exact_mod_cast eq
    simp [one] at even
  have sh := rational_shape (n:=5) (by decide) t k
  have pol : rationalJones 5 t k=poly m := by
    simp [rationalJones,jonesSumPolynomial,Finset.sum_range_succ,poly,m];ring
  have h := discr_value ne
  rw [←pol,signed_eq_discr sh.1 sh.2.1 (by decide),sh.2.2] at h
  dsimp [delta,m] at h ⊢
  exact_mod_cast h

theorem disc_eight (t k : ℕ) : (actualDisc 5 t k:ZMod 8)=5 := by
  rw [actual_delta]
  let u := (2^(t+2*k)+1)/3
  have eq : (jonesConstant (t+2*k):ℤ)=2*(u:ℤ) := by simp [jonesConstant,u]
  have test : ∀ z : ZMod 8,delta (2*z)=5 := by decide +kernel
  simpa only [eq,delta,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using test (u:ZMod 8)

theorem odd_nonsquare (t : ℕ) {B : Finset ℕ} (odd : Odd B.card) :
    ¬IsSquare (∏ k∈B,actualDisc 5 t k) := by
  rintro ⟨v,h⟩
  have red := congrArg (Int.castRingHom (ZMod 8)) h
  have pow : (5:ZMod 8)^B.card=5 := by
    obtain ⟨j,eq⟩ := odd
    rw [eq,pow_succ,pow_mul,show (5:ZMod 8)^2=1 by decide,one_pow,one_mul]
  have no : ∀ v : ZMod 8,(5:ZMod 8)≠v*v := by decide
  apply no (v:ZMod 8)
  simpa only [map_prod,map_mul,Int.coe_castRingHom,disc_eight,prod_const,pow] using red

theorem all_quintic_square_classes (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k∈B,actualDisc 5 t k) := by
  filter_upwards [even_subbanks (n:=5) (by decide) A] with t h
  intro odd B sub ne
  rcases Nat.even_or_odd B.card with ev|od
  · exact h odd B sub ne ev
  · exact odd_nonsquare t od

#print axioms actual_delta
#print axioms disc_eight
#print axioms all_quintic_square_classes
end
end CunninghamChain.QuinticBanks
