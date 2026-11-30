import HosoyaQuadraticPowerCoefficients
import HosoyaLocalRootCounts

/-! Reduction of the progression return coefficient in the integral Fibonacci algebra. -/
namespace Arxiv.«2211.10788».ProgressionDensities
open IndexDivisors QuadraticAlgebra
noncomputable section
variable (p : ℕ)

private def reducePair (u : Q) : QuadraticAlgebra (ZMod p) 1 1 := ⟨u.re,u.im⟩

private theorem reduce_mul (u v : Q) :
    reducePair p (u*v)=reducePair p u*reducePair p v := by
  apply QuadraticAlgebra.ext <;> simp [reducePair,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem reduce_pow (u : Q) (n : ℕ) : reducePair p (u^n)=(reducePair p u)^n := by
  induction n with
  | zero => apply QuadraticAlgebra.ext <;> simp [reducePair]
  | succ n ih => rw [pow_succ,pow_succ,reduce_mul,ih]

private theorem start_pair (r : ℕ) : reducePair p (start*w^r)=upperIndexStart (ZMod p) r := by
  have next := upper_coeff (r+1)
  rw [pow_succ,←mul_assoc] at next
  change (start*w^r).re*1+(start*w^r).im*0+1*(start*w^r).im*1=lucasFibonacciSum (r+1) at next
  simp only [mul_one,mul_zero,add_zero,one_mul,upper_coeff] at next
  have rel : ((start*w^r).re:ZMod p)+(lucasFibonacciSum r:ZMod p)=(lucasFibonacciSum (r+1):ZMod p) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n:ZMod p)) next
  apply QuadraticAlgebra.ext
  · change ((start*w^r).re:ZMod p)=_ - _
    exact eq_sub_of_add_eq rel
  · change ((start*w^r).im:ZMod p)=_
    rw [upper_coeff]
    rfl

theorem coefficient_zero_iff (r e : ℕ) :
    ((upperIndexStart (ZMod p) r)^e).im=0 ↔ p∣progressionPowerCoefficient r e := by
  rw [←start_pair,←reduce_pow]
  exact ZMod.natCast_eq_zero_iff ..

#print axioms coefficient_zero_iff
end
end Arxiv.«2211.10788».ProgressionDensities
