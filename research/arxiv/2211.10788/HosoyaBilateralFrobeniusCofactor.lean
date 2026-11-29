import HosoyaShiftedCofactorSize

/-! The reflected Frobenius cofactor is a bilateral Hosoya term. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open CongruenceClosure ShiftedPrimeTails

private theorem signed_add_two (z : ℤ) : signed (z+2)=signed z+signed (z+1) := by
  unfold signed
  rw [show z+1+2=z+2+1 by ring, Int.fib_add_two (z+2), Int.fib_add_two z]
  ring

private theorem backward (z : ℤ) (m : ℕ) :
    signed z * Nat.fib (m+1) - signed (z+1) * Nat.fib m = (-1:ℤ)^m * signed (z-m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have step :=  signed_add_two (z-1)
    rw [show z-1+2=z+1 by ring, sub_add_cancel] at step
    have h := ih (z-1)
    rw [sub_add_cancel,show z-1-(m:ℤ)=z-((m+1:ℕ):ℤ) by push_cast;ring] at h
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ,step]
    linear_combination -h

theorem conjugate_eq_signed (r m : ℕ) :
    conjugateCofactor r m = (-1:ℤ)^m * signed ((r:ℤ)-m) := by
  simpa only [conjugateCofactor,signed_nat,←Nat.cast_add_one] using backward (r:ℤ) m

#print axioms conjugate_eq_signed
end Arxiv.«2211.10788».SignedPrimeTails
