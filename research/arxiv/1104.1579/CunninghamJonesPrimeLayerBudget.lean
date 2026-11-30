import CunninghamJonesTypicalBinaryOrders
import CunninghamJonesCyclotomicLayerCounts
import CunninghamJonesConjugateMaskPacking
import Mathlib.Data.Nat.Sqrt

/-! In prime degree, the multiplicative order pays for the dyadic factor packing. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem prime_binary_layer {q : ℕ} (hp : q.Prime) (odd : Odd q) :
    binaryCount (cyclotomic q (ZMod 2))=(q-1)/orderOf (2:ZMod q) := by
  have cop := odd.coprime_two_left
  let : NeZero (q:ZMod 2) :=
    ⟨fun h => Nat.prime_two.coprime_iff_not_dvd.mp cop ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have nd := (squarefree_iff_nodup_normalizedFactors (cyclotomic_ne_zero q (ZMod 2))).mp
    (squarefree_cyclotomic q (ZMod 2))
  have count := normalizedFactors_cyclotomic_card (p:=2) (f:=1) (K:=ZMod 2) (by decide) cop
  rw [Multiset.toFinset_card_of_nodup nd,←orderOf_units,ZMod.coe_unitOfCoprime] at count
  simpa only [binaryCount,pow_one,Nat.cast_ofNat,Nat.totient_prime hp] using count

theorem prime_dyadic_factor_bound {q : ℕ} (hp : q.Prime) (odd : Odd q) :
    (localFactors q).card ≤ 2+(q-1)/orderOf (2:ZMod q) := by
  have nz : (X^q-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero hp.pos (1:ZMod 2)
  have linear : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
  have one : binaryCount (cyclotomic 1 (ZMod 2))=1 := by
    simp [cyclotomic_one,binaryCount,normalizedFactors_irreducible linear]
  have b := binary_factor_bound hp.pos
  rw [binaryCount_mul X_ne_zero nz,show binaryCount X=1 by simp [binaryCount,normalizedFactors_irreducible irreducible_X],
    ←prod_cyclotomic_eq_X_pow_sub_one hp.pos (ZMod 2),binaryCount_prod _ _ (fun d _ => cyclotomic_ne_zero d _),
    hp.divisors,Finset.sum_insert (by simpa using hp.ne_one.symm),Finset.sum_singleton,
    one,prime_binary_layer hp odd] at b
  omega

def orderCost (L : ℕ→ℕ) (q : ℕ) := (q.sqrt+1)*L q

theorem sufficient_layer_bound {L : ℕ→ℕ} {q : ℕ} (ok : sufficientOrder L q) :
    (localFactors q).card ≤ 2+orderCost L q := by
  obtain ⟨p,odd,good⟩ := ok
  let r := orderOf (2:ZMod q)
  let v := L q*r
  let u := q.sqrt+1
  have qs : q≤u^2 := (Nat.lt_succ_sqrt' q).le
  have qr : q≤v^2 := good
  have prod : q≤u*v := by
    rcases le_total u v with le|le
    · exact qs.trans (by simpa [sq] using Nat.mul_le_mul_left u le)
    · exact qr.trans (by simpa [sq] using Nat.mul_le_mul_right v le)
  apply (prime_dyadic_factor_bound p odd).trans
  apply Nat.add_le_add_left
  apply Nat.div_le_of_le_mul
  have h := (Nat.sub_le q 1).trans prod
  simpa [orderCost,u,v,r,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h

#print axioms prime_dyadic_factor_bound
#print axioms sufficient_layer_bound
end
end CunninghamChain.JonesFactorCounting
