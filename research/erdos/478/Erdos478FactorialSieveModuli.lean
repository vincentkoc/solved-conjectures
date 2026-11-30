import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! The factorial-square modulus contains the previous periods. At each
prime step it gains one coprime prime-square coordinate. -/

namespace Erdos478.PrimeLengthSieve

def factorialMod (n : ℕ) := n.factorial^2

instance factorialMod_neZero (n : ℕ) : NeZero (factorialMod n) := ⟨pow_ne_zero _ (Nat.factorial_ne_zero n)⟩

theorem factorial_mod_succ (n : ℕ) : factorialMod (n+1)=factorialMod n*(n+1)^2 := by
  simp only [factorialMod,Nat.factorial_succ,mul_pow,mul_comm ((n+1)^2)]

theorem factorial_prime_coordinate {n : ℕ} (prime : (n+1).Prime) :
    (factorialMod n).Coprime ((n+1)^2) := by
  have no : ¬(n+1)∣n.factorial := by
    rw [prime.dvd_factorial]
    omega
  exact (prime.coprime_iff_not_dvd.mpr no).symm.pow_left 2 |>.pow_right 2

theorem factorial_contains_period {n : ℕ} (large : 5≤n+1) : (n+1)-1∣factorialMod n := by
  rw [Nat.add_sub_cancel,factorialMod,pow_two]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) le_rfl) _

theorem factorial_contains_four {n : ℕ} (large : 5≤n+1) : 4∣factorialMod n := by
  change 2^2∣n.factorial^2
  exact pow_dvd_pow_of_dvd (Nat.dvd_factorial (by decide : 0<2) (by omega)) 2

#print axioms factorialMod
#print axioms factorialMod_neZero
#print axioms factorial_mod_succ
#print axioms factorial_prime_coordinate
#print axioms factorial_contains_period
#print axioms factorial_contains_four
end Erdos478.PrimeLengthSieve
