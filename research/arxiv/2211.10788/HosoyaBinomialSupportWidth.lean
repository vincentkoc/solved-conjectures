import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-! The support width of each factor is bounded by that of its binomial product. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
variable {K : Type*} [Field K]

theorem factor_support_width {P Q : K[X]} {a b : K} {i j s t : ℕ}
    (qn : Q≠0) (prod : P*Q=C a*X^i+C b*X^j)
    (hs : P.coeff s≠0) (ht : P.coeff t≠0) :
    s+min i j ≤ t+max i j := by
  have pn : P≠0 := by intro zero; simp [zero] at hs
  have nz := mul_ne_zero pn qn
  have ends (k : ℕ) (hk : (P*Q).coeff k≠0) : k=i ∨ k=j := by
    by_contra! neither
    apply hk
    rw [prod,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    simp [neither.1,neither.2]
  have low := ends (P*Q).natTrailingDegree ((coeff_natTrailingDegree_eq_zero).not.mpr nz)
  have high := ends (P*Q).natDegree ((coeff_natDegree (p:=P*Q)) ▸ (leadingCoeff_ne_zero.mpr nz))
  rw [natTrailingDegree_mul pn qn] at low
  rw [natDegree_mul pn qn] at high
  have ps := le_natDegree_of_ne_zero hs
  have pt := natTrailingDegree_le_of_ne_zero ht
  have qq := le_natDegree_of_ne_zero (coeff_natTrailingDegree_eq_zero.not.mpr qn)
  omega

#print axioms factor_support_width
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
