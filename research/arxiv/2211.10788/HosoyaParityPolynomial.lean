import HosoyaSplitRecurrences
import HosoyaBinaryAmplitudes

/-! A common rational shift polynomial for the constant and the two Hosoya frequencies on each parity. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset HosoyaRadicalClasses
noncomputable section

def parityTrace (d : ℕ) : ℚ := QuadraticAlgebra.trace (phi^(2*d))
def parityNorm (d : ℕ) : ℚ := QuadraticAlgebra.norm (phi^(2*d))
def parityPolynomial (d : ℕ) : ℚ[X] :=
  (X^2-1)*(X^4-C (parityTrace d)*X^2+C (parityNorm d))

private theorem phi_star : star phi=conjugate := by
  ext <;> simp [phi,conjugate,QuadraticAlgebra.im_one]
  rfl

private theorem parity_trace (d : ℕ) :
    algebraMap ℚ Golden (parityTrace d)=(phi^d)^2+(conjugate^d)^2 := by
  have e := QuadraticAlgebra.algebraMap_trace_eq_add_star (phi^(2*d))
  rw [star_pow,phi_star,mul_comm 2 d,pow_mul,pow_mul] at e
  unfold parityTrace
  rw [mul_comm 2 d,pow_mul]
  exact e
private theorem parity_norm (d : ℕ) :
    algebraMap ℚ Golden (parityNorm d)=(phi^d)^2*(conjugate^d)^2 := by
  have e := QuadraticAlgebra.algebraMap_norm_eq_mul_star (phi^(2*d))
  rw [star_pow,phi_star,mul_comm 2 d,pow_mul,pow_mul] at e
  unfold parityNorm
  rw [mul_comm 2 d,pow_mul]
  exact e

theorem parity_polynomial_splits (d : ℕ) :
    ((parityPolynomial d).map (algebraMap ℚ Golden)).Splits := by
  let u := phi^d
  let v := conjugate^d
  have e : (parityPolynomial d).map (algebraMap ℚ Golden) =
      ((X-C 1)*(X-C (-1)))*((X-C u)*(X-C (-u)))*((X-C v)*(X-C (-v))) := by
    simp only [parityPolynomial,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_pow,map_X,Polynomial.map_one,map_C,
      parity_trace,parity_norm,map_add,map_mul,map_pow,map_neg,map_one,u,v]
    ring
  rw [e]
  exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul
    ((Splits.X_sub_C _).mul (Splits.X_sub_C _))).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))

theorem parity_polynomial_monic (d : ℕ) : (parityPolynomial d).Monic := by
  apply Monic.mul (monic_X_pow_sub_C 1 (by decide : 2 ≠ 0))
  rw [sub_eq_add_neg,add_assoc]
  apply (monic_X_pow 4).add_of_left
  compute_degree
  norm_num

def residual (d : ℕ) (f : ℕ→ℚ) (n : ℕ) : ℚ :=
  f (n+6)-(parityTrace d+1)*f (n+4)+(parityNorm d+parityTrace d)*f (n+2)-parityNorm d*f n

theorem parity_polynomial_apply (d : ℕ) (f : ℕ→ℚ) (n : ℕ) :
    aeval sequenceShift (parityPolynomial d) f n=residual d f n := by
  have e : parityPolynomial d = X^6-C (parityTrace d+1)*X^4+
      C (parityNorm d+parityTrace d)*X^2-C (parityNorm d) := by
    simp only [parityPolynomial,map_add,map_one]; ring
  rw [e]
  simp only [map_sub,map_add,map_pow,aeval_X,map_mul,aeval_C,LinearMap.sub_apply,
    LinearMap.add_apply,Module.End.mul_apply,Module.algebraMap_end_apply,Pi.smul_apply,
    Pi.sub_apply,Pi.add_apply,smul_eq_mul,shift_power,residual]
  ring

theorem upper_residual (r d n : ℕ) :
    residual d (fun i => (lucasFibonacciSum (r+d*i):ℚ)) n = 0 := by
  apply (algebraMap ℚ Golden).injective
  simp only [residual,map_sub,map_add,map_mul,map_natCast,map_one,map_zero,
    parity_trace,parity_norm]
  rw [binet_progression,binet_progression,binet_progression,binet_progression]
  simp only [pow_add]
  ring

#print axioms parity_polynomial_splits
#print axioms upper_residual
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
