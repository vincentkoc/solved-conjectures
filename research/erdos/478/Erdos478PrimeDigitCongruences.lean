import Erdos478PrimeSquareDigits
import Erdos478PrimeDigitSliceCount
import Erdos478PrimeDigitConjugacy

/-! The first and second digits modulo q squared can be tested independently
of the sign and power exponent on any coprime older residue modulus. -/

namespace Erdos478.PrimeLengthSieve
open Finset
open scoped Classical
noncomputable section

theorem signed_digit_periods {q k j : ℕ} [Fact q.Prime] {a : ZMod q}
    (nz : 1+a≠0) (four : k≡j [MOD 4]) (power : k≡j [MOD q-1]) :
    signedDigit q k a=signedDigit q j a := by
  change k%4=j%4 at four
  change k%(q-1)=j%(q-1) at power
  have sign : (-1:ZMod q)^(k/2)=(-1)^(j/2) := by
    by_cases h : k/2%2=0
    · rw [(Nat.even_iff.mpr h).neg_one_pow,(Nat.even_iff.mpr (show j/2%2=0 by omega)).neg_one_pow]
    · rw [(Nat.odd_iff.mpr (show k/2%2=1 by omega)).neg_one_pow,
        (Nat.odd_iff.mpr (show j/2%2=1 by omega)).neg_one_pow]
  have red (n : ℕ) : (1+a)^n=(1+a)^(n%(q-1)) := calc
    _ = (1+a)^((q-1)*(n/(q-1))+n%(q-1)) := congrArg ((1+a)^·) (Nat.div_add_mod n (q-1)).symm
    _ = _ := by rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow,one_mul]
  unfold signedDigit
  rw [sign,red k,power,←red j]

theorem digit_witness_of_residues {q k j : ℕ} [hp : Fact q.Prime] {a : ZMod q}
    (w : a∈winningDigits q j) (four : k≡j [MOD 4]) (power : k≡j [MOD q-1])
    (digit : k%q^2=primeDigitRep q a) : q<k ∧ digitWitness q k := by
  have aw : a≠0 ∧ 1+a≠0 ∧ ¬IsSquare (signedDigit q j a) := (mem_filter.mp w).2
  obtain ⟨rem,cast⟩ := recover_prime_digit a digit
  have valpos : 0<a.val := by
    by_contra! z
    apply aw.1
    rw [←ZMod.natCast_zmod_val a,show a.val=0 by omega,Nat.cast_zero]
  have room := Nat.mod_le k (q^2)
  rw [digit,primeDigitRep] at room
  have mul := Nat.le_mul_of_pos_right q valpos
  refine ⟨by omega,rem,?_,?_,?_⟩
  · rw [cast]; exact aw.1
  · rw [cast]; exact aw.2.1
  · rw [cast,signed_digit_periods aw.2.1 four power]
    exact aw.2.2

#print axioms signed_digit_periods
#print axioms digit_witness_of_residues
end
end Erdos478.PrimeLengthSieve
