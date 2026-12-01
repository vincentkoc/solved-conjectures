import WallLucasPrimeTaylor
import WallLucasPrimeSlope

/-! Exact normalized increments for an odd prime trace and an arbitrary horizontal index. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Polynomial

theorem fib_eval_mod {p : ℕ} {x : ℤ} (hx : x ≡ 1 [ZMOD (p : ℤ)]) (m : ℕ) :
    (((fibPoly m).eval x : ℤ) : ZMod p) = (Nat.fib m : ZMod p) := by
  have e : (fibPoly m).eval x ≡ (fibPoly m).eval 1 [ZMOD (p : ℤ)] :=
    Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp hx).trans (sub_dvd_eval_sub 1 x (fibPoly m)))
  rw [fib_eval_one] at e
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr e

theorem vertical_step {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y u : ℤ} (k : ℕ)
    (hx : x ≡ 1 [ZMOD (p : ℤ)]) (h : y - x = (p : ℤ) ^ (k + 1) * u) :
    ∃ v : ℤ, (tracePoly p).eval y - (tracePoly p).eval x = (p : ℤ) ^ (k + 2) * v ∧
      (v : ZMod p) = Nat.fib p * (u : ZMod p) := by
  let t : ℤ := (p : ℤ) ^ k
  have hy : y = x + p*t*u := by rw [pow_succ] at h; dsimp [t]; linarith only [h]
  obtain ⟨b,c,eq⟩ := prime_expansion hp ho x (p*t*u)
  refine ⟨(fibPoly p).eval x * u + p*b*t*u^2 + p*c*t^2*u^3, ?_, ?_⟩
  · rw [hy, eq, pow_add]
    dsimp [t]
    ring
  · push_cast
    simp [fib_eval_mod hx]

theorem horizontal_step {p : ℕ} {x y u : ℤ} (k m : ℕ)
    (hx : x ≡ 1 [ZMOD (p : ℤ)]) (h : y - x = (p : ℤ) ^ (k + 1) * u) :
    ∃ v : ℤ, (tracePoly m).eval y - (tracePoly m).eval x = (p : ℤ) ^ (k + 1) * v ∧
      (v : ZMod p) = (m : ZMod p) * Nat.fib m * (u : ZMod p) := by
  let t : ℤ := (p : ℤ) ^ k
  have hy : y = x + p*t*u := by rw [pow_succ] at h; dsimp [t]; linarith only [h]
  obtain ⟨c,eq⟩ := exists_mul_sq_add_linear_part_eq_eval_add (tracePoly m) x (p*t*u)
  rw [trace_derivative, eval_mul, eval_natCast] at eq
  refine ⟨m * (fibPoly m).eval x * u + p*c*t*u^2, ?_, ?_⟩
  · rw [hy, ← eq, pow_succ]
    dsimp [t]
    ring
  · push_cast
    simp [fib_eval_mod hx]

#print axioms WallSunSun.TraceCounts.fib_eval_mod
#print axioms WallSunSun.TraceCounts.vertical_step
#print axioms WallSunSun.TraceCounts.horizontal_step

end WallSunSun.TraceCounts
