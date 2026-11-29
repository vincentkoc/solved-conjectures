import HosoyaHalfFactorConics
import HosoyaPartialOrderCriterion

/-! A certified divisor of the Fibonacci or Lucas half-index factor suffices for primality. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

theorem certified_partial_factor (upper : Bool) (m J d : ℕ)
    (split : (halfIndexFactors upper (m+1)).2=d*J) (pos : 0<J) (cut : 2039*d^4≤J) :
    (value upper m).Prime ↔ HasOrderCertificate (value upper m) J := by
  let t := m+1
  let f := halfIndexFactors upper t
  let parity := decide (t%2=0)
  let fib := fibFactor upper t
  have eq : value upper m=f.1*f.2+1 := value_factored upper m
  obtain ⟨hp,_,rp,bound⟩ := factor_bounds upper m
  have conic : (value upper m:ℤ)∣leading fib*(f.1:ℤ)^2+middle parity+trailing fib*(f.2:ℤ)^2 := by
    use (if t%2=0 then 5 else -5)
    rw [eq]
    push_cast
    exact (cassini_factors upper m).trans (mul_comm ..)
  exact partial_certificate parity fib eq hp rp bound split pos conic cut

theorem partial_factor_of_fifth_power (upper : Bool) (m J : ℕ)
    (part : J∣(halfIndexFactors upper (m+1)).2)
    (cut : 2039*(halfIndexFactors upper (m+1)).2^4≤J^5) :
    (value upper m).Prime ↔ HasOrderCertificate (value upper m) J := by
  obtain ⟨d,hd⟩ := part
  have sp : (halfIndexFactors upper (m+1)).2=d*J := hd.trans (Nat.mul_comm _ _)
  have rp := (factor_bounds upper m).2.2.1
  have pos : 0<J := by
    have both : 0<J ∧ 0<d := by simpa [hd] using rp
    exact both.1
  apply certified_partial_factor upper m J d sp pos
  rw [sp,mul_pow,←Nat.mul_assoc,show J^5=J*J^4 by ring] at cut
  exact Nat.le_of_mul_le_mul_right cut (pow_pos pos _)

theorem half_factor_size (upper : Bool) (m : ℕ) :
    (halfIndexFactors upper (m+1)).2≤2*(halfIndexFactors upper (m+1)).1 := by
  let a := Nat.fib (m+1)
  let b := Nat.fib (m+1+1)
  have ab : a≤b := Nat.fib_mono (by omega)
  have ba : b≤2*a := by
    dsimp [a,b]
    rw [show m+1+1=m+2 by omega,Nat.fib_add_two]
    have := Nat.fib_mono (show m ≤ m+1 by omega)
    omega
  cases upper <;> by_cases ev : (m+1)%2=0 <;>
    simp only [halfIndexFactors,ev,↓reduceIte,Bool.false_eq_true] <;>
    change _≤2*_ <;> omega

/-- In terms of the candidate value alone, a partial factor of order
at least a constant times its two-fifths power suffices on either diagonal. -/
theorem partial_order_from_value (upper : Bool) (m J : ℕ) (part : J∣(halfIndexFactors upper (m+1)).2)
    (cut : 8156*(value upper m)^2≤J^5) :
    (value upper m).Prime ↔ HasOrderCertificate (value upper m) J := by
  let f := halfIndexFactors upper (m+1)
  have eq : value upper m=f.1*f.2+1 := value_factored upper m
  have small : f.2≤2*f.1 := half_factor_size upper m
  have sq : f.2^2≤2*value upper m := by nlinarith only [eq,Nat.mul_le_mul_right f.2 small]
  apply partial_factor_of_fifth_power upper m J part
  change 2039*f.2^4≤J^5
  nlinarith only [Nat.pow_le_pow_left sq 2,cut]

#print axioms certified_partial_factor
#print axioms partial_factor_of_fifth_power
#print axioms partial_order_from_value
end
end Arxiv.«2211.10788».HalfIndexOrder
