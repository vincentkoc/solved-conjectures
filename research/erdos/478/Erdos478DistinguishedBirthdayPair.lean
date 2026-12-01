import Erdos478BirthdayDerivativeBounds

/-! Forcing two distinguished singleton labels into a sample leaves at
least the unconditional chance of passing every other fiber test. -/
namespace Erdos478.BirthdayBounds
open Polynomial
open scoped Polynomial

noncomputable def pairPolynomial (s d : ℕ) : ℕ[X] := factor 1^s*factor 2^d

theorem pair_derivatives (s d : ℕ) : derivativeBounds (s+2*d) (pairPolynomial s d) := by
  have single (i : ℕ) : derivativeBounds i (factor 1^i) := by
    induction i with
    | zero => simpa only [pow_zero] using derivative_bounds_one
    | succ i ih => simpa only [pow_succ] using append_fiber ih 0
  induction d with
  | zero => simpa [pairPolynomial] using single s
  | succ d ih =>
    have h := append_fiber ih 1
    simpa only [pairPolynomial,pow_succ,←mul_assoc,show s+2*(d+1)=(s+2*d)+2 by omega] using h

theorem two_marked_derivative {N : ℕ} {P : ℕ[X]} (bounds : derivativeBounds N P) :
    ∃ W : ℕ[X],((N+2 : ℕ) : ℕ[X])*((N+1 : ℕ) : ℕ[X])*P=derivative (derivative ((1+X)^2*P))+W := by
  obtain ⟨U,W,one,two⟩ := bounds
  have second : derivative (derivative ((1+X)^2*P))=2*P+4*(1+X)*derivative P+(1+X)^2*derivative (derivative P) := by
    simp [pow_two,derivative_mul,derivative_add];ring
  refine ⟨W+4*U,?_⟩
  rw [second]
  calc
    _=(N : ℕ[X])^2*P+3*((N : ℕ[X])*P)+2*P := by push_cast;ring
    _=_ := by rw [two,one];ring

theorem marked_pair_count (s d h : ℕ) :
    (pairPolynomial (s+2) d).coeff (h+2)*((h+2)*(h+1))≤
      ((s+2*d+2)*(s+2*d+1))*(pairPolynomial s d).coeff h := by
  let P := pairPolynomial s d
  have eq : (1+X)^2*P=pairPolynomial (s+2) d := by simp [P,pairPolynomial,factor,pow_add];ring
  obtain ⟨W,hw⟩ := two_marked_derivative (pair_derivatives s d)
  change _=derivative (derivative ((1+X)^2*P))+W at hw
  rw [eq] at hw
  have c := congrArg (fun Q : ℕ[X] ↦ Q.coeff h) hw
  simp only [coeff_add,coeff_derivative] at c
  change (((s+2*d+2 : ℕ) : ℕ[X])*((s+2*d+1 : ℕ) : ℕ[X])*P).coeff h=_ at c
  rw [mul_assoc,coeff_natCast_mul,coeff_natCast_mul] at c
  change (s+2*d+2)*((s+2*d+1)*P.coeff h)=_ at c
  change _≤((s+2*d+2)*(s+2*d+1))*P.coeff h
  rw [mul_assoc]
  exact (show _=(pairPolynomial (s+2) d).coeff (h+1+1)*(h+1+1)*(h+1) by ring).le.trans (c ▸ Nat.le_add_right _ _)

#print axioms pairPolynomial
#print axioms pair_derivatives
#print axioms two_marked_derivative
#print axioms marked_pair_count
end Erdos478.BirthdayBounds
