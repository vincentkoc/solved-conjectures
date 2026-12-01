import BuchiIntegerCubicBound
import Mathlib.NumberTheory.Chebyshev

/-! A primorial divisibility condition on the shift in an actual translated Büchi run. -/

set_option pp.fullNames true

open Finset Nat
namespace Buchi.ConicWindow

theorem prime_dvd_shift {M H p : ℕ} {x a : ℤ}
    (run : ∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a))
    (size : 4 ≤ H) (length : 2*H ≤ M+1) (prime : p.Prime) (big : 96 < p)
    (budget : 96*p^2 < H^3) : (p:ℤ) ∣ a := by
  let _ : Fact p.Prime := ⟨prime⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp
  by_contra nz
  have odd : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  by_cases width : H ≤ p
  · exact (Nat.not_lt_of_ge (run_cubic odd run nz size length width)) budget
  have bad := run_cubic (H:=p) odd run nz (by omega) (by omega) le_rfl
  have lt := Nat.mul_lt_mul_of_pos_right big (show 0 < p^2 by positivity)
  nlinarith only [bad,lt]

theorem primorial_dvd_shift {M H Y : ℕ} {x a : ℤ}
    (run : ∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a))
    (size : 4 ≤ H) (length : 2*H ≤ M+1) (budget : 96*Y^2 < H^3) :
    primorial Y ∣ primorial 96 * a.natAbs := by
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_primes_dvd _ (fun p hp => (prime_of_mem_primesLE hp).prime)
  intro p hp
  have prime := prime_of_mem_primesLE hp
  by_cases small : p ≤ 96
  · exact dvd_mul_of_dvd_left (prime.dvd_primorial_iff.mpr small) _
  apply dvd_mul_of_dvd_right
  have hd := prime_dvd_shift run size length prime (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left (le_of_mem_primesLE hp) 2)) budget)
  rwa [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at hd

theorem log_height {M H Y : ℕ} {x a : ℤ}
    (run : ∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) (nz : a ≠ 0)
    (size : 4 ≤ H) (length : 2*H ≤ M+1) (budget : 96*Y^2 < H^3) :
    Chebyshev.theta Y - Chebyshev.theta 96 ≤ Real.log (a.natAbs:ℝ) := by
  have pos : 0 < a.natAbs := Int.natAbs_pos.mpr nz
  have bound := Nat.le_of_dvd (Nat.mul_pos (primorial_pos 96) pos)
    (primorial_dvd_shift run size length budget)
  have lg := Real.log_le_log (by exact_mod_cast primorial_pos Y)
    (show (primorial Y:ℝ) ≤ ((primorial 96:ℝ) * (a.natAbs:ℝ)) by exact_mod_cast bound)
  rw [Real.log_mul (by exact_mod_cast primorial_ne_zero 96) (by exact_mod_cast pos.ne')] at lg
  have eq (n : ℕ) : Chebyshev.theta n = Real.log (primorial n:ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast]
  rw [eq,show Chebyshev.theta 96 = _ from eq 96]
  linarith

#print axioms Buchi.ConicWindow.prime_dvd_shift
#print axioms Buchi.ConicWindow.primorial_dvd_shift
#print axioms Buchi.ConicWindow.log_height

end Buchi.ConicWindow
