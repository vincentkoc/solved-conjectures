import Erdos478DistinguishedBirthdayPair

/-! Each new potential matching pair costs at least its unconditional
hit probability, even after conditioning on survival of earlier tests. -/
namespace Erdos478.BirthdayBounds
open Polynomial
open scoped Polynomial

theorem pair_recurrence (s d h : ℕ) :
    (pairPolynomial (s+2) d).coeff (h+2)=
      (pairPolynomial s (d+1)).coeff (h+2)+(pairPolynomial s d).coeff h := by
  have eq : pairPolynomial (s+2) d=pairPolynomial s (d+1)+X^2*pairPolynomial s d := by
    simp [pairPolynomial,factor,pow_succ];ring
  rw [eq,coeff_add,coeff_X_pow_mul]

theorem pair_step (s d h : ℕ) (fits : h+2≤s+2*d+2) :
    let M := (s+2*d+2)*(s+2*d+1)
    let H := (h+2)*(h+1)
    M*(pairPolynomial s (d+1)).coeff (h+2)≤(M-H)*(pairPolynomial (s+2) d).coeff (h+2) := by
  let M := (s+2*d+2)*(s+2*d+1)
  let H := (h+2)*(h+1)
  let before := (pairPolynomial (s+2) d).coeff (h+2)
  let after := (pairPolynomial s (d+1)).coeff (h+2)
  let rest := (pairPolynomial s d).coeff h
  have compare : H≤M := Nat.mul_le_mul fits (by omega)
  have fall : H*before≤M*rest := by simpa only [H,before,mul_comm H before,M,rest] using marked_pair_count s d h
  have eq : before=after+rest := pair_recurrence s d h
  change M*after≤(M-H)*before
  rw [Nat.sub_mul]
  have mul := congrArg (M*·) eq
  rw [Nat.mul_add] at mul
  omega

theorem pair_product_bound (N d h : ℕ) (room : 2*d≤N) (fits : h+2≤N) :
    let M := N*(N-1)
    let H := (h+2)*(h+1)
    M^d*(pairPolynomial (N-2*d) d).coeff (h+2)≤(M-H)^d*N.choose (h+2) := by
  induction d with
  | zero =>
    simp only [mul_zero,Nat.sub_zero,pairPolynomial,pow_zero,mul_one,one_mul,factor,Nat.cast_one,
      coeff_one_add_X_pow,Nat.cast_id,le_refl]
  | succ d ih =>
    let s := N-2*(d+1)
    have eq : N=s+2*d+2 := by dsimp [s];omega
    have one := pair_step s d h (eq ▸ fits)
    let M := N*(N-1)
    let H := (h+2)*(h+1)
    have step : M*(pairPolynomial s (d+1)).coeff (h+2)≤(M-H)*(pairPolynomial (N-2*d) d).coeff (h+2) := by
      simpa only [M,H,eq,show s+2*d+2-1=s+2*d+1 by omega,show s+2*d+2-2*d=s+2 by omega] using one
    have prev := ih (by omega)
    change M^d*(pairPolynomial (N-2*d) d).coeff (h+2)≤(M-H)^d*N.choose (h+2) at prev
    change M^(d+1)*(pairPolynomial s (d+1)).coeff (h+2)≤(M-H)^(d+1)*N.choose (h+2)
    calc
      _=M^d*(M*(pairPolynomial s (d+1)).coeff (h+2)) := by ring
      _≤M^d*((M-H)*(pairPolynomial (N-2*d) d).coeff (h+2)) := Nat.mul_le_mul_left _ step
      _=(M-H)*(M^d*(pairPolynomial (N-2*d) d).coeff (h+2)) := by ring
      _≤(M-H)*((M-H)^d*N.choose (h+2)) := Nat.mul_le_mul_left _ prev
      _=_ := by ring

#print axioms pair_recurrence
#print axioms pair_step
#print axioms pair_product_bound
end Erdos478.BirthdayBounds
