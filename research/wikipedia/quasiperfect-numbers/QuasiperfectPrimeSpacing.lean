import FormalConjectures.Wikipedia.QuasiperfectNumbers

/-! # Least prime factors in coprime splits of quasiperfect numbers -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

/-- Each proper divisor is at most the quotient by the least prime factor. -/
theorem weighted_proper_sum (b : ℕ) :
    b.minFac * (∑ d ∈ b.properDivisors, d) ≤ b.properDivisors.card * b := by
  rw [Finset.mul_sum]
  calc
    ∑ d ∈ b.properDivisors, b.minFac * d ≤ ∑ _ ∈ b.properDivisors, b := by
      apply Finset.sum_le_sum
      intro d hd
      have hdiv := (Nat.mem_properDivisors.mp hd).1
      have hmin := Nat.minFac_le_of_dvd (Nat.one_lt_div_of_mem_properDivisors hd)
        (Nat.div_dvd_of_dvd hdiv)
      exact (Nat.mul_le_mul_right d hmin).trans (Nat.div_mul_cancel hdiv).le
    _ = _ := by simp

/-- In every coprime split of a quasiperfect number, the next prime is bounded
by the prefix and the number of proper divisors of the cofactor. -/
theorem minFac_lt_prefix (a b : ℕ) (hb : 1 < b) (hab : a.Coprime b)
    (hq : Quasiperfect (a * b)) :
    b.minFac < 2 * a * b.properDivisors.card := by
  have ha : a ≠ 0 := by rintro rfl; simp [Quasiperfect] at hq
  let s := σ 1 a
  let t := ∑ d ∈ b.properDivisors, d
  have ht : 1 ≤ t := by
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hb)
  have he : s * (t + b) = 2 * a * b + 1 := by
    unfold Quasiperfect at hq
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab,
      ArithmeticFunction.sigma_one_apply b, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hq
    simpa [s, t, mul_assoc] using hq
  have hs : s < 2 * a := by
    by_contra! h
    have := Nat.mul_le_mul h (Nat.add_le_add_right ht b)
    nlinarith [Nat.pos_of_ne_zero ha]
  have hprod : b < s * t := by
    have := Nat.mul_le_mul_right b (show s+1 ≤ 2*a from hs)
    nlinarith
  have hle : b.minFac * (s * t) ≤ (s * b.properDivisors.card) * b := by
    simpa [t, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul_left s (weighted_proper_sum b)
  have hlt : b.minFac * b < (s * b.properDivisors.card) * b :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hprod (Nat.minFac_pos b)) hle
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right hlt)
    (Nat.mul_le_mul_right _ hs.le)

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.weighted_proper_sum
#print axioms QuasiperfectNumbers.DivisorSpacing.minFac_lt_prefix
