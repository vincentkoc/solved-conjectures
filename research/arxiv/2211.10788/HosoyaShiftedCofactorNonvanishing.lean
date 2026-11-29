import LucasFibonacciCongruenceClosure

/-! The two possible Frobenius cofactor values are nonzero. Modulo 11
the conjugate value is a product of powers of the two Fibonacci roots. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open CongruenceClosure

def conjugateCofactor (r m : ℕ) : ℤ :=
  (lucasFibonacciSum r:ℤ)*Nat.fib (m+1)-(lucasFibonacciSum (r+1):ℤ)*Nat.fib m

theorem fib_conjugate_eleven (m : ℕ) :
    (Nat.fib (m+1):ZMod 11)-4*Nat.fib m=(-3)^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m+1+1=m+2 by omega,Nat.fib_add_two,Nat.cast_add,pow_succ,←ih]
    have e : (12:ZMod 11)=1 := by decide
    linear_combination -(Nat.fib m:ZMod 11)*e

theorem conjugate_residue (r m : ℕ) :
    (conjugateCofactor r m:ZMod 11)=4^r*(-3)^m := by
  simp only [conjugateCofactor,Int.cast_sub,Int.cast_mul,Int.cast_natCast,upper_mod_eleven,pow_succ]
  rw [←fib_conjugate_eleven]
  ring

theorem conjugate_nonzero (r m : ℕ) : conjugateCofactor r m≠0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro z
  have eq := conjugate_residue r m
  rw [z,Int.cast_zero] at eq
  exact (mul_ne_zero (pow_ne_zero _ (by decide : (4:ZMod 11)≠0))
    (pow_ne_zero _ (by decide : (-3:ZMod 11)≠0))) eq.symm

#print axioms fib_conjugate_eleven
#print axioms conjugate_nonzero
end Arxiv.«2211.10788».ShiftedPrimeTails
