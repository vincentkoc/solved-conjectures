import EulerPowerOddPrime
import EulerPowerUnitCount

/-! An original height bound from every odd prime with p-1 dividing the exponent. -/

set_option pp.fullNames true

open Finset

namespace EulerSumOfPowers.Height

private theorem signed_factor {p e x y : ℕ} (hp : p.Prime) (odd : Odd p)
    (xy : x < y) (unit : ¬p ∣ y) (div : p^e ∣ y^2-x^2) :
    p^e ∣ y-x ∨ p^e ∣ y+x := by
  have mul : (y-x)*(y+x)=y^2-x^2 := by
    have le := xy.le
    zify [le, Nat.pow_le_pow_left le 2]
    ring
  rw [←mul] at div
  by_cases sub : p ∣ y-x
  · left
    have cop : ¬p ∣ y+x := by
      intro plus
      have d := dvd_add sub plus
      rw [show y-x+(y+x)=2*y by omega] at d
      rcases hp.dvd_mul.mp d with a|a
      · have bad := (Nat.dvd_prime Nat.prime_two).mp a
        obtain ⟨t,ht⟩ := odd
        have := hp.two_le
        omega
      · exact unit a
    exact ((hp.coprime_iff_not_dvd.mpr cop).pow_left e).dvd_of_dvd_mul_right div
  · right
    exact ((hp.coprime_iff_not_dvd.mpr sub).pow_left e).dvd_of_dvd_mul_left div

/-- For every admissible odd prime, the complete original positive equation forces a
height bound using half of p-1 as the degree on its right-hand base. -/
theorem original_odd_prime {p n k b : ℕ} (hp : p.Prime) (odd : Odd p) (hn : 1 < n)
    (hk : 0 < k) (period : p-1 ∣ k) (small : n < p^(padicValNat p k+1))
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (sum : ∑ i, (a i)^k=b^k) :
    p^(k-padicValNat p k) < 2*b^((p-1)/2) := by
  obtain ⟨u,v,_,lt,le,hu,hv,gap⟩ := normalized_exception hp hk hn small a ha sum
    (prime_power_indicator hp hk period)
  have pr := prime_signed_power hp odd hk period lt hu hv gap
  let t := (p-1)/2
  have eqn : t*2=p-1 := by obtain ⟨s,hs⟩ := odd; dsimp [t]; omega
  have pos : t ≠ 0 := by have := hp.two_le; omega
  have l := Nat.pow_lt_pow_left lt pos
  have toB := Nat.pow_le_pow_left le t
  have two : p^(k-padicValNat p k) ∣ (v^t)^2-(u^t)^2 := by simpa only [←pow_mul,eqn] using pr
  rcases signed_factor hp odd l (fun h => hv (hp.dvd_of_dvd_pow h)) two with d|d
  · have := Nat.le_of_dvd (by omega : 0 < v^t-u^t) d
    change _ < 2*b^t
    omega
  · have := Nat.le_of_dvd (by omega : 0 < v^t+u^t) d
    change _ < 2*b^t
    omega

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.original_odd_prime
