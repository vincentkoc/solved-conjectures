import EulerPowerDyadicHeight
import EulerPowerUnitCount

/-! The number of odd summands in the original equation is determined modulo a power of two. -/

set_option pp.fullNames true

open Finset

namespace EulerSumOfPowers.Height

/-- An even kth power is zero and an odd kth power is one modulo 2^(v₂(k)+2). -/
theorem power_odd_indicator (x k : ℕ) (hk : 2 < k) (he : Even k) :
    x^k ≡ (if Odd x then 1 else 0) [MOD 2^(padicValNat 2 k+2)] := by
  split_ifs with hx
  · by_cases h1 : x=1
    · simpa only [h1,one_pow] using (Nat.ModEq.refl 1 (n:=2^(padicValNat 2 k+2)))
    have nb : ¬ 2 ∣ x := by obtain ⟨v,hv⟩ := hx; omega
    have xp : 1 < x := by obtain ⟨v,hv⟩ := hx; omega
    have powbig : 1 < x^k := one_lt_pow₀ xp (by omega)
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' powbig.le).mpr
    exact (padicValNat_dvd_iff_le (by omega : x^k-1 ≠ 0)).mpr
      (padicValNat.pow_two_sub_one_ge xp nb (by omega) he)
  · have hx2 : 2 ∣ x := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hx))
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_trans (pow_dvd_pow 2 (padicValNat_add_le_self hk)) (pow_dvd_pow_of_dvd hx2 _)

/-- The original equation below the binary threshold has an exponentially large base. -/
theorem original_dyadic {n k b : ℕ} (a : Fin n → ℕ) (hn : 1 < n) (hk : 2 < k) (he : Even k)
    (small : n < 2^(padicValNat 2 k+2)) (ha : ∀ i, 0 < a i) (sum : ∑ i, (a i)^k=b^k) :
    2^(k-padicValNat 2 k) < 2*b := by
  have ind (x : ℕ) := power_odd_indicator x k hk he
  have cast (x : ℕ) : Odd x ↔ ¬2 ∣ x := by rw [←even_iff_two_dvd,Nat.not_even_iff_odd]
  obtain ⟨u,v,_,lt,le,hu,hv,gap⟩ := normalized_exception Nat.prime_two (by omega) hn small a ha sum
    (fun x => by simpa only [cast,ite_not] using ind x)
  have h := dyadic_height lt ((cast u).mpr hu) ((cast v).mpr hv) (by omega) he gap
  omega

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.power_odd_indicator
#print axioms EulerSumOfPowers.Height.original_dyadic
