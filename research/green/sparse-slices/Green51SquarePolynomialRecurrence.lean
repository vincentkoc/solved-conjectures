import Green51FourIndependencePolynomials
import Mathlib.Algebra.Polynomial.Derivative

/-! # A positive recurrence for the square independence polynomial -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionProfiles Polynomial Finset
open scoped Polynomial

theorem square_derivative : derivative squareP = 4+4*X := by
  unfold squareP
  simp [derivative_add,derivative_mul,derivative_pow]
  ring

theorem positive_recurrence (r : ℕ) :
    ∃ R : ℕ[X], derivative (squareP^r) + 2*(X*derivative (squareP^r)) + R =
      C (4*r)*(squareP^r) := by
  cases r with
  | zero => exact ⟨0,by simp⟩
  | succ r =>
    refine ⟨C (4*(r+1)) * X * squareP^r,?_⟩
    rw [derivative_pow_succ,square_derivative,pow_succ]
    simp only [map_mul,map_add,map_one,map_ofNat,Nat.cast_id]
    unfold squareP
    ring

theorem next_coefficient (r k : ℕ) (hk : k≤2*r) :
    (squareP^r).coeff (k+1) * (k+1) ≤ 2*(2*r-k)*(squareP^r).coeff k := by
  obtain ⟨R,h⟩ := positive_recurrence r
  have e := congrArg (fun P : ℕ[X] => P.coeff k) h
  have shift (P : ℕ[X]) : (X * derivative P).coeff k = k*P.coeff k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_id,Nat.mul_comm]
  change _ = _ at e
  simp only [coeff_add,show (2 : ℕ[X])=C 2 by norm_num,coeff_C_mul,shift,coeff_derivative,Nat.cast_id] at e
  have t : (2*r-k)+k=2*r := Nat.sub_add_cancel hk
  nlinarith only [e,congrArg (fun z : ℕ => 2*z*(squareP^r).coeff k) t,
    Nat.zero_le (R.coeff k)]

end Green51SliceThreshold

#print axioms Green51SliceThreshold.square_derivative
#print axioms Green51SliceThreshold.positive_recurrence
#print axioms Green51SliceThreshold.next_coefficient
