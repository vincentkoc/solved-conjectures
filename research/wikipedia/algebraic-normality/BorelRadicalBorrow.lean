import BorelRadicalDigitWeights

/-! The top digits just below a multiple of a radix power give an explicit lower bound. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

theorem append_digit {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {a : ℕ} (ha : a < b) :
    weight b (a + b * m) = a + weight b m := by
  rw [weight_split hb, Nat.add_mul_div_left _ _ (by omega : 0 < b)]
  simp [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha]

theorem saturated_digits {b a : ℕ} (hb : 2 ≤ b) (ha : 0 < a) (k : ℕ) :
    weight b (a * b ^ k - 1) = (b - 1) * k + weight b (a - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : 0 < a * b ^ k := by positivity
    have eq : a * b ^ (k+1) - 1 = (b - 1) + b * (a * b ^ k - 1) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_sub]
      have hc : b ≤ b * (a * b ^ k) := by simpa using Nat.mul_le_mul_left b hf
      rw [Nat.mul_comm b (a * b ^ k)] at hc ⊢
      omega
    rw [eq, append_digit hb _ (by omega), ih, Nat.mul_succ]
    omega

theorem weight_quotient {b : ℕ} (hb : 2 ≤ b) (m e : ℕ) : weight b (m / b ^ e) ≤ weight b m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have h := weight_split hb (m / b ^ e)
    omega

theorem borrow_lower {b a T E y : ℕ} (hb : 2 ≤ b) (ha : 0 < a) (hE : E ≤ T)
    (below : y < a * b ^ T) (nearby : a * b ^ T ≤ y + b ^ E) :
    (b - 1) * (T - E) ≤ weight b y := by
  let u := a * b ^ (T - E)
  let v := b ^ E
  have uv : a * b ^ T = u * v := by
    dsimp [u,v]
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hE]
  rw [uv] at below nearby
  have up : 0 < u := by dsimp [u]; positivity
  have vp : 0 < v := by dsimp [v]; positivity
  have eq : y / v = u - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul]
      simp only [Nat.one_mul]
      omega
    · rwa [Nat.sub_add_cancel up]
  have w := weight_quotient hb y E
  change weight b (y / v) ≤ weight b y at w
  rw [eq, saturated_digits hb ha] at w
  omega

#print axioms AlgebraicNormality.RadicalDigits.append_digit
#print axioms AlgebraicNormality.RadicalDigits.saturated_digits
#print axioms AlgebraicNormality.RadicalDigits.weight_quotient
#print axioms AlgebraicNormality.RadicalDigits.borrow_lower

end AlgebraicNormality.RadicalDigits
