import Mathlib

/-! Integer polynomial parts of scaled square roots of even geometric sums. -/
open Polynomial
namespace CunninghamChain.JonesRunge

def oddProduct : ℕ → ℤ
  | 0 => 1
  | q+1 => (2*(q:ℤ)+1)*oddProduct q

def scale : ℕ → ℤ
  | 0 => 1
  | q+1 => 2*((q:ℤ)+1)*scale q

noncomputable def truncation : ℕ → ℤ[X]
  | 0 => 1
  | q+1 => C (oddProduct (q+1)) + C (2*((q:ℤ)+1))*X*truncation q

theorem oddProduct_pos (q : ℕ) : 0 < oddProduct q := by
  induction q with
  | zero => decide
  | succ q ih => rw [oddProduct]; positivity

theorem scale_pos (q : ℕ) : 0 < scale q := by
  induction q with
  | zero => decide
  | succ q ih => rw [scale]; positivity

theorem differential (q : ℕ) :
    2*X*(X-1)*derivative (truncation q) -
      (C (2*(q:ℤ))*X-C (2*(q:ℤ)+1))*truncation q =
      C ((2*(q:ℤ)+1)*oddProduct q) := by
  induction q with
  | zero => simp [truncation,oddProduct]
  | succ q ih =>
    rw [truncation]
    simp only [map_add, derivative_C, zero_add, derivative_mul, derivative_X, zero_mul, mul_one]
    simp only [Nat.cast_succ,oddProduct,map_add,map_mul,map_one,map_ofNat] at *
    linear_combination 2*(C (q:ℤ)+1)*X*ih

theorem truncation_top (q : ℕ) :
    (truncation q).natDegree = q ∧ (truncation q).leadingCoeff = scale q := by
  induction q with
  | zero => simp [truncation,scale]
  | succ q ih =>
    have hn : truncation q ≠ 0 := fun h => by
      have hi := ih.2
      rw [h,leadingCoeff_zero] at hi
      exact (ne_of_gt (scale_pos q)) hi.symm
    have hpos : 2*((q:ℤ)+1) ≠ 0 := by positivity
    have hdeg : (C (2*((q:ℤ)+1))*X*truncation q).natDegree=q+1 := by
      rw [mul_assoc, natDegree_C_mul hpos,natDegree_mul (by exact X_ne_zero) hn, natDegree_X,ih.1];omega
    have hlt : (C (oddProduct (q+1))).natDegree <
        (C (2*((q:ℤ)+1))*X*truncation q).natDegree := by rw [natDegree_C,hdeg];omega
    constructor
    · simpa only [truncation,natDegree_add_eq_right_of_natDegree_lt hlt] using hdeg
    · rw [truncation,leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
        leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,leadingCoeff_X,mul_one,ih.2,scale]

#print axioms differential
#print axioms truncation_top
end CunninghamChain.JonesRunge
