import WallLucasPowerTraces
import WallLucasTracePolynomials

/-! The nonzero Fibonacci slope of the prime trace away from the discriminant prime. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

theorem lucas_as_fib (n : ℕ) :
    lucasNumber n = 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n := by
  cases n with
  | zero => decide
  | succ n =>
    have e := congrArg (Polynomial.eval (1 : ℤ)) (trace_fib n)
    rw [trace_eval, Polynomial.eval_add, fib_eval_one, fib_eval_one] at e
    change lucasNumber (n + 1) = _ at e
    rw [e]
    push_cast [Nat.fib_add_two]
    ring

theorem trace_discriminant (n : ℕ) :
    (lucasNumber n)^2 - 5 * (Nat.fib n : ℤ)^2 = 4 * (-1)^n := by
  rw [lucas_as_fib]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (-1 : ℤ) n]
    change (2 * (Nat.fib (n + 2) : ℤ) - Nat.fib (n + 1))^2 - _ = _
    push_cast [Nat.fib_add_two]
    linarith only [ih]

theorem prime_slope {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p ≠ 5) : ¬ p ∣ Nat.fib p := by
  intro hf
  let : Fact p.Prime := ⟨hp⟩
  have l := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (prime_trace hp)
  have f := (ZMod.natCast_eq_zero_iff (Nat.fib p) p).mpr hf
  have e := congrArg (Int.castRingHom (ZMod p)) (trace_discriminant p)
  rw [ho.neg_one_pow] at e
  simp only [Int.coe_castRingHom] at e
  push_cast at e l
  rw [l, f] at e
  have z : (5 : ZMod p) = 0 := by linear_combination e
  have dvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp z
  exact h5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd |>.resolve_left hp.ne_one)

#print axioms WallSunSun.TraceCounts.lucas_as_fib
#print axioms WallSunSun.TraceCounts.trace_discriminant
#print axioms WallSunSun.TraceCounts.prime_slope

end WallSunSun.TraceCounts
