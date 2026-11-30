import BunyakovskyPolynomialResidues

/-! # The local loss for a degree-d polynomial sieve -/

namespace Bunyakovsky.AlmostPrimeValues

private theorem taylor_bounds (d : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1-d*x ≤ (1-x)^d ∧ (1-x)^d ≤ 1-d*x+d^2*x^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    push_cast
    have h : 0 ≤ 1-x := by linarith
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_right ih.1 h)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg x)]
    · apply le_trans (mul_le_mul_of_nonneg_right ih.2 h) _
      nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (pow_nonneg h0 3),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg x),sq_nonneg x]

/-- Locally, d forbidden residues cost at most a convergent quadratic
correction to the d-th power of the ordinary Mertens factor. -/
theorem local_mertens_correction {x : ℝ} (d : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (small : d*x ≤ 1/2) :
    (1-x)^d*(1-2*d^2*x^2) ≤ 1-d*x := by
  have h := taylor_bounds d h0 h1
  have lower : 1/2 ≤ (1-x)^d := by linarith only [h.1,small]
  have hmul := mul_le_mul_of_nonneg_right lower (show 0 ≤ 2*(d:ℝ)^2*x^2 by positivity)
  nlinarith only [h.2,hmul]

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.local_mertens_correction
