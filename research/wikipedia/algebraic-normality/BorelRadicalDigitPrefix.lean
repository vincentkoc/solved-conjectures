import BorelRadicalDigitWeights
import Mathlib.Algebra.Order.Floor.Semifield

/-! Prefix sums for the digits used in the original normality predicate. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

noncomputable def scaledFloor (b : ℕ) (x : ℝ) (N : ℕ) : ℕ := ⌊(b : ℝ)^N * x⌋₊

theorem prefix_quotient {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (N : ℕ) :
    scaledFloor b x (N+1) / b = scaledFloor b x N := by
  unfold scaledFloor
  rw [← Nat.floor_div_natCast, pow_succ]
  congr 1
  field_simp

theorem prefix_digit {b : ℕ} (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    scaledFloor b x (N+1) % b = NormalNumber.digitSeq b x N := by
  have hx' : Int.fract x + (⌊x⌋₊ : ℝ) = x := by
    rw [natCast_floor_eq_intCast_floor hx, Int.fract_add_floor]
  have hs : (b : ℝ) ^ (N+1) * x =
      (b : ℝ) ^ (N+1) * Int.fract x + ((b^(N+1) * ⌊x⌋₊ : ℕ) : ℝ) := by
    push_cast
    rw [← mul_add, hx']
  rw [scaledFloor, hs, Nat.floor_add_natCast (mul_nonneg (by positivity) (Int.fract_nonneg x)),
    NormalNumber.digitSeq, Nat.add_mod, pow_succ]
  simp [pow_succ, Nat.mul_mod]

theorem prefix_weight {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    weight b (scaledFloor b x N) = weight b ⌊x⌋₊ +
      ∑ j ∈ Finset.range N, NormalNumber.digitSeq b x j := by
  induction N with
  | zero => simp [scaledFloor]
  | succ n ih =>
    rw [weight_split hb, prefix_quotient hb, prefix_digit x hx, ih, Finset.sum_range_succ]
    omega

#print axioms AlgebraicNormality.RadicalDigits.prefix_quotient
#print axioms AlgebraicNormality.RadicalDigits.prefix_digit
#print axioms AlgebraicNormality.RadicalDigits.prefix_weight

end AlgebraicNormality.RadicalDigits
