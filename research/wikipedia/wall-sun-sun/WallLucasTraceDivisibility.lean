import WallLucasPowerTraces
import WallLucasTracePolynomials

/-! A horizontal trace congruence for every odd multiplier and the exact prime-square test. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

theorem difference_factor {s : ℕ} (hs : Odd s) (m : ℕ) :
    ∃ c : ℤ, lucasNumber (s * m) - lucasNumber m =
      (lucasNumber s - 1) * ((m : ℤ) * Nat.fib m + c * (lucasNumber s - 1)) := by
  obtain ⟨c, h⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add
    (tracePoly m) 1 (lucasNumber s - 1)
  have hx : 1 + (lucasNumber s - 1) = lucasNumber s := by ring
  rw [hx, trace_derivative, Polynomial.eval_mul, Polynomial.eval_natCast, fib_eval_one,
    trace_eval, trace_eval, ← multiple_trace hs] at h
  change c * (lucasNumber s - 1)^2 + _ + lucasNumber m = lucasNumber (s*m) at h
  exact ⟨c, by linarith only [h]⟩

theorem trace_gcd {s : ℕ} (hs : Odd s) (m : ℕ) :
    Int.gcd ((lucasNumber s - 1)^2) (lucasNumber (s*m) - lucasNumber m) =
      (lucasNumber s - 1).natAbs * Int.gcd (lucasNumber s - 1) ((m : ℤ) * Nat.fib m) := by
  obtain ⟨c, h⟩ := difference_factor hs m
  rw [h, pow_two, Int.gcd_mul_left, Int.gcd_add_mul_right_right]

theorem prime_square_test {p : ℕ} (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    lucasNumber (p * m) ≡ lucasNumber m [ZMOD (p : ℤ)^2] ↔
      IsWallSunSunPrime p ∨ p ∣ m ∨ p ∣ Nat.fib m := by
  obtain ⟨c, fac⟩ := difference_factor ho m
  have hd : (p : ℤ) ∣ lucasNumber p - 1 := Int.modEq_iff_dvd.mp (prime_trace hp).symm
  obtain ⟨u, hu⟩ := hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have nz := pp.ne_zero
  have w : IsWallSunSunPrime p ↔ (p : ℤ) ∣ u := by
    constructor
    · intro h
      have h' := Int.modEq_iff_dvd.mp h.lucasNumber_modeq.symm
      rw [hu, pow_two] at h'
      exact (mul_dvd_mul_iff_left nz).mp h'
    · intro h
      refine ⟨hp, Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
      rw [hu, pow_two]
      exact mul_dvd_mul_left _ h
  rw [Int.modEq_comm, Int.modEq_iff_dvd, fac, hu, pow_two, ← mul_assoc,
    mul_assoc (p : ℤ) u, mul_dvd_mul_iff_left nz, pp.dvd_mul, w]
  have extra : (p : ℤ) ∣ c * (p * u) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_assoc c (p : ℤ) u, dvd_add_left extra, pp.dvd_mul, Int.natCast_dvd_natCast, Int.natCast_dvd_natCast]

#print axioms WallSunSun.TraceCounts.difference_factor
#print axioms WallSunSun.TraceCounts.trace_gcd
#print axioms WallSunSun.TraceCounts.prime_square_test

end WallSunSun.TraceCounts
