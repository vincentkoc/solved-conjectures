import CunninghamOffsetConductorBand

/-! The least admissible shifted center is trapped between primitive-prime products. -/
namespace CunninghamChain.ShiftedDivisor
open Finset
open scoped Classical
noncomputable section

theorem lower_center_dvd {k h : ℕ} (pos : 0<k) (one : offsetDivisor h k=1) :
    centerProduct (k+1)∣h+2 := by
  let A := conductorPrimes (k+1)
  have even : 2∣h := by
    by_contra bad
    have v := divisor_valuation h k Nat.prime_two
    simp [one,localExponent,pos.ne',bad] at v
  have divides (q : ℕ) (hq : q∈A) : q∣h+2 := by
    obtain ⟨small,pr,odd,full⟩ := conductor_spec.mp hq
    exact long_conductor_forced pr odd full (by omega) one
  have prod : (∏ q∈A,q)∣h+2 := by
    apply prod_dvd_of_isRelPrime _ divides
    intro q hq r hr ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (conductor_spec.mp hq).2.1
      (conductor_spec.mp hr).2.1).mpr ne)
  have cop : Nat.Coprime 2 (∏ q∈A,q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨_,pr,odd,_⟩ := conductor_spec.mp hq
    exact (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
  exact cop.mul_dvd_of_dvd_of_dvd (by omega) prod

theorem upper_center_admissible (k : ℕ) : offsetDivisor (centerProduct (bandEnd k)-2) k=1 := by
  let c := centerProduct (bandEnd k)
  have two : 2∣c := dvd_mul_right ..
  have ge : 2≤c := center_two_le _
  apply prod_eq_one
  intro q hq
  have pr := Nat.prime_of_mem_primesLE hq
  change q^(localExponent (c-2) k q)=1
  suffices localExponent (c-2) k q=0 by simp only [this,pow_zero]
  by_cases beyond : bandEnd k≤q
  · exact outside_band pr beyond _
  · by_cases eq : q=2
    · subst q
      simp [localExponent,show 2∣c-2 by omega]
    · by_cases full : orderOf (2:ZMod q)=q-1
      · have odd : 2<q := by have := pr.two_le;omega
        have mem := conductor_spec.mpr ⟨le_of_lt (lt_of_not_ge beyond),pr,odd,full⟩
        have div : q∣c := (dvd_prod_of_mem (fun r : ℕ => r) mem).trans (dvd_mul_left ..)
        have gap : (↑(c-2):ZMod q)+2=0 := by
          have h := (ZMod.natCast_eq_zero_iff ((c-2)+2) q).mpr (by rwa [Nat.sub_add_cancel ge])
          simpa only [Nat.cast_add,Nat.cast_ofNat] using h
        simp [localExponent,eq,gap]
      · simp [localExponent,eq,full]

theorem admissible_offset_exists (k : ℕ) : ∃ h,offsetDivisor h k=1 :=
  ⟨_,upper_center_admissible k⟩

def leastOffset (k : ℕ) := Nat.find (admissible_offset_exists k)

theorem least_offset_bounds {k : ℕ} (pos : 0<k) :
    offsetDivisor (leastOffset k) k=1 ∧ centerProduct (k+1)∣leastOffset k+2 ∧
      leastOffset k+2≤centerProduct (bandEnd k) := by
  have atLeast : offsetDivisor (leastOffset k) k=1 := Nat.find_spec (admissible_offset_exists k)
  have atMost := Nat.find_min' (admissible_offset_exists k) (upper_center_admissible k)
  change leastOffset k≤_ at atMost
  have two := center_two_le (bandEnd k)
  exact ⟨atLeast,lower_center_dvd pos atLeast,by omega⟩

#print axioms least_offset_bounds
end
end CunninghamChain.ShiftedDivisor
