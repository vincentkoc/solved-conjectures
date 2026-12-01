import Mathlib.Algebra.Polynomial.Taylor
import FormalConjectures.Wikipedia.WallSunSun

/-! The first derivative of the Lucas trace polynomial controls its change with the trace parameter. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Polynomial

noncomputable def tracePoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * tracePoly (n + 1) + tracePoly n

noncomputable def fibPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => X * fibPoly (n + 1) + fibPoly n

theorem trace_eval (x : ℤ) (n : ℕ) :
    (tracePoly n).eval x = LucasSequence.V x (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly, LucasSequence.V]
  | one => simp [tracePoly, LucasSequence.V]
  | more n h₀ h₁ => simp [tracePoly, LucasSequence.V, h₀, h₁]

theorem fib_eval_one (n : ℕ) : (fibPoly n).eval 1 = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibPoly]
  | one => simp [fibPoly]
  | more n h₀ h₁ => simp [fibPoly, h₀, h₁, Nat.fib_add_two, add_comm]

theorem trace_fib (n : ℕ) : tracePoly (n + 1) = fibPoly (n + 2) + fibPoly n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly, fibPoly]
  | one => simp [tracePoly, fibPoly]; ring
  | more n h₀ h₁ =>
    change X * tracePoly (n + 2) + tracePoly (n + 1) = _
    rw [h₁, h₀]
    change X * (fibPoly (n + 3) + fibPoly (n + 1)) + (fibPoly (n + 2) + fibPoly n) =
      (X * fibPoly (n + 3) + fibPoly (n + 2)) + (X * fibPoly (n + 1) + fibPoly n)
    ring

theorem trace_derivative (n : ℕ) : (tracePoly n).derivative = (n : ℤ[X]) * fibPoly n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly]
  | one => simp [tracePoly, fibPoly]
  | more n h₀ h₁ =>
    change (X * tracePoly (n + 1) + tracePoly n).derivative = _
    rw [derivative_add, derivative_mul, derivative_X, h₀, h₁, trace_fib]
    change _ = ((n + 2 : ℕ) : ℤ[X]) * (X * fibPoly (n + 1) + fibPoly n)
    rw [show fibPoly (n + 2) = X * fibPoly (n + 1) + fibPoly n by rfl]
    push_cast
    ring

#print axioms WallSunSun.TraceCounts.trace_eval
#print axioms WallSunSun.TraceCounts.fib_eval_one
#print axioms WallSunSun.TraceCounts.trace_fib
#print axioms WallSunSun.TraceCounts.trace_derivative

end WallSunSun.TraceCounts
