import EulerPowerOddCount
import EulerPowerPrimeHeight

/-! Height thresholds on the pinned Euler conjecture, including whole infinite families of exponents. -/

set_option pp.fullNames true

open Finset

namespace EulerSumOfPowers.Height

/-- For at most seven summands, every even exponent above five imposes the binary
exponential bound, uniformly in the exponent and in all the bases. -/
theorem at_most_seven {n k b : ℕ} (hn : 1<n) (few : n≤7) (hk : 5<k) (he : Even k)
    (a : Fin n → ℕ) (ha : ∀ i, 0<a i) (eqn : ∑ i, (a i)^k=b^k) : 2^k < 2*k*b := by
  have kn : 0<k := by omega
  have s : 1 ≤ padicValNat 2 k := (padicValNat_dvd_iff_le kn.ne').mp (by
    simpa using (even_iff_two_dvd.mp he : 2 ∣ k))
  have powbig : (8:ℕ) ≤ 2^(padicValNat 2 k+2) :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 3≤padicValNat 2 k+2 by omega)
  have h := original_dyadic a hn (by omega) he (by omega) ha eqn
  have cap := Nat.le_of_dvd kn (pow_padicValNat_dvd : 2^padicValNat 2 k ∣ k)
  have v := padicValNat_add_le_self (p:=2) (show 2<k by omega)
  have prod := Nat.mul_lt_mul_of_pos_right h (pow_pos (by decide : 0<2) (padicValNat 2 k))
  rw [←pow_add,Nat.sub_add_cancel (by omega)] at prod
  exact prod.trans_le (by nlinarith only [Nat.mul_le_mul_left (2*b) cap])

/-- For k=2^r or 3·2^r and every possible counterexample to k≤n, the original
right-hand base exceeds 2^(k-r)/2. -/
theorem dyadic_exponents {r n k b : ℕ} (hn : 1<n) (hk : 5<k) (nr : n<k)
    (family : k=2^r ∨ k=3*2^r) (a : Fin n → ℕ) (ha : ∀ i, 0<a i)
    (eqn : ∑ i, (a i)^k=b^k) : 2^(k-r) < 2*b := by
  have rpos : r ≠ 0 := by intro h; subst r; norm_num at family; omega
  have div : 2 ∣ 2^r := dvd_pow_self 2 rpos
  have ve : padicValNat 2 (2^r) = r := by rw [padicValNat.pow,padicValNat_self,mul_one]
  have v : padicValNat 2 k=r := by
    rcases family with h|h
    · simpa only [h] using ve
    · rw [h,padicValNat.mul (by decide) (pow_ne_zero _ (by decide)),ve]
      have : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      omega
  have he : Even k := by
    apply even_iff_two_dvd.mpr
    rcases family with h|h
    · simpa only [h] using div
    · rw [h]; exact dvd_mul_of_dvd_right div 3
  have small : n<2^(padicValNat 2 k+2) := by rw [v,pow_add]; norm_num; omega
  simpa only [v] using original_dyadic a hn (by omega) he small ha eqn

/-- If k+1 is prime, every putative counterexample for this k obeys the nearly
quadratic lower bound (k+1)^k < 2 b^(k/2). -/
theorem prime_successor {n k b : ℕ} (hn : 1<n) (hk : 5<k) (nr : n<k) (prime : (k+1).Prime)
    (a : Fin n → ℕ) (ha : ∀ i, 0<a i) (eqn : ∑ i, (a i)^k=b^k) :
    (k+1)^k < 2*b^(k/2) := by
  have v : padicValNat (k+1) k=0 := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt
    (by omega) (by omega))
  have g := original_odd_prime prime (prime.odd_of_ne_two (by omega)) hn (by omega : 0<k)
    (by simp) (by simpa [v] using (show n<k+1 by omega)) a ha eqn
  simpa only [v,Nat.sub_zero,Nat.add_sub_cancel] using g

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.at_most_seven
#print axioms EulerSumOfPowers.Height.dyadic_exponents
#print axioms EulerSumOfPowers.Height.prime_successor
