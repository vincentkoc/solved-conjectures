import Erdos478PrimeGapDigitObstruction
import Erdos478FiniteFieldDigitCensus

/-! Whichever reduced exponent and sign have already been fixed, at
least half the nonzero second digits, up to one exception, qualify. -/

namespace Erdos478.PrimeLengthSieve
open Finset Function
open scoped Classical
noncomputable section

def winningDigits (q k : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ.filter fun a => a≠0 ∧ 1+a≠0 ∧ ¬IsSquare (signedDigit q k a)

theorem signed_digit_bijective {q k : ℕ} [Fact q.Prime] (pos : 0<k) (cop : (q-1).Coprime k) :
    Bijective (signedDigit q k) := by
  apply Finite.injective_iff_bijective.mp
  intro a b eq
  have nonsign : (-1:ZMod q)^(k/2)≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have subeq : 1-(1+a)^k=1-(1+b)^k := mul_left_cancel₀ nonsign eq
  apply add_left_cancel (a:=1)
  apply (prime_field_power_bijective pos cop).injective
  linear_combination -subeq

theorem winning_digit_count {q k : ℕ} [Fact q.Prime] (odd : q≠2) (pos : 0<k)
    (cop : (q-1).Coprime k) : q≤2*(winningDigits q k).card+3 := by
  let raw := univ.filter fun a : ZMod q => ¬IsSquare (signedDigit q k a)
  let ns := nonsquareValues (ZMod q)
  have ns_mem (a : ZMod q) : a∈ns ↔ ¬IsSquare a := by
    simp only [ns,nonsquareValues,mem_filter,mem_univ,true_and]
  let e := Equiv.ofBijective (signedDigit q k) (signed_digit_bijective pos cop)
  have card : raw.card=ns.card := by
    apply card_nbij' e e.symm
    · intro a ha
      exact (ns_mem (e a)).mpr ((mem_filter.mp ha).2)
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change ¬IsSquare (e (e.symm a))
      rw [e.apply_symm_apply]
      exact (ns_mem a).mp ha
    · intro a _; exact e.symm_apply_apply a
    · intro a _; exact e.apply_symm_apply a
  have erased : raw.erase (-1)=winningDigits q k := by
    ext a
    simp only [raw,winningDigits,mem_erase,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨ne,no⟩
      refine ⟨?_,?_,no⟩
      · rintro rfl
        exact no (by simp [signedDigit])
      · intro hi
        apply ne
        linear_combination hi
    · rintro ⟨_,ne,no⟩
      exact ⟨fun e => ne (by rw [e]; simp),no⟩
  have loss : raw.card≤(raw.erase (-1)).card+1 := by
    by_cases h : (-1:ZMod q)∈raw
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  have count := field_nonsquare_count (ZMod q) (by rwa [ringChar.eq (ZMod q) q])
  rw [ZMod.card] at count
  change 2*ns.card+1=q at count
  rw [erased] at loss
  omega

#print axioms winningDigits
#print axioms signed_digit_bijective
#print axioms winning_digit_count
end
end Erdos478.PrimeLengthSieve
