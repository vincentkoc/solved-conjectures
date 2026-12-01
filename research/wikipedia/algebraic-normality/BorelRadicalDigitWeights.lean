import FormalConjectures.Wikipedia.AlgebraicNormality
import Mathlib.Data.Nat.Digits.Lemmas

/-! Digit sums and the loss under addition and multiplication caused by carries. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

open Finset

def weight (b n : ℕ) : ℕ := (b.digits n).sum

theorem weight_split {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    weight b n = n % b + weight b (n / b) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight]
  · simp [weight, Nat.digits_eq_cons_digits_div hb hn]

theorem weight_shift {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : weight b (b * n) = weight b n := by
  rw [weight_split hb (b * n)]
  simp [Nat.mul_div_cancel_left _ (by omega : 0 < b)]

theorem carry_identity {b : ℕ} (hb : 2 ≤ b) (n K : ℕ) (hK : Nat.log b n + 1 ≤ K) :
    (b - 1) * (∑ i ∈ range K, n / b ^ (i + 1)) + weight b n = n := by
  have sums : (∑ i ∈ range (Nat.log b n + 1), n / b ^ (i + 1)) =
      ∑ i ∈ range K, n / b ^ (i + 1) := by
    apply sum_subset (range_mono hK)
    intro i _ hi
    have ge : Nat.log b n + 1 ≤ i := by simpa using hi
    apply Nat.div_eq_of_lt
    exact (Nat.lt_pow_succ_log_self hb n).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have e := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := b) n
  rw [← sums, e]
  exact Nat.sub_add_cancel (Nat.digit_sum_le b n)

theorem weight_add {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) :
    weight b (x + y) ≤ weight b x + weight b y := by
  let K := Nat.log b (x + y) + 1
  have fx := carry_identity hb x K (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right x y)))
  have fy := carry_identity hb y K (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_left y x)))
  have fxy := carry_identity hb (x + y) K le_rfl
  have sa : (∑ i ∈ range K, x / b ^ (i + 1)) + (∑ i ∈ range K, y / b ^ (i + 1)) ≤
      ∑ i ∈ range K, (x + y) / b ^ (i + 1) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => Nat.div_add_div_le_add_div
  have combined := Nat.mul_le_mul_left (b - 1) sa
  rw [Nat.mul_add] at combined
  omega

theorem weight_repeated_add {b : ℕ} (hb : 2 ≤ b) (x r : ℕ) :
    weight b (x * r) ≤ weight b x * r := by
  induction r with
  | zero => simp [weight]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (weight_add hb _ _).trans (Nat.add_le_add_right ih _)

theorem weight_mul {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) :
    weight b (x * y) ≤ weight b x * weight b y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases eq_or_ne y 0 with rfl | hy
    · simp [weight]
    have smaller :=  ih (y / b) (Nat.div_lt_self (by omega) hb)
    have eq : x * y = x * (y % b) + b * (x * (y / b)) := by
      calc
        _ = x * (y % b + b * (y / b)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    calc
      _ = weight b (x * (y % b) + b * (x * (y / b))) := congrArg (weight b) eq
      _ ≤ _ := weight_add hb _ _
      _ = weight b (x * (y % b)) + weight b (x * (y / b)) := by rw [weight_shift hb]
      _ ≤ weight b x * (y % b) + weight b x * weight b (y / b) :=
        Nat.add_le_add (weight_repeated_add hb _ _) smaller
      _ = _ := by rw [← Nat.mul_add, ← weight_split hb]

theorem weight_pow {b : ℕ} (hb : 2 ≤ b) (x d : ℕ) : weight b (x ^ d) ≤ weight b x ^ d := by
  induction d with
  | zero => simpa only [pow_zero, weight] using Nat.digit_sum_le b 1
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (weight_mul hb _ _).trans (Nat.mul_le_mul_right _ ih)

#print axioms AlgebraicNormality.RadicalDigits.weight_split
#print axioms AlgebraicNormality.RadicalDigits.weight_shift
#print axioms AlgebraicNormality.RadicalDigits.carry_identity
#print axioms AlgebraicNormality.RadicalDigits.weight_add
#print axioms AlgebraicNormality.RadicalDigits.weight_repeated_add
#print axioms AlgebraicNormality.RadicalDigits.weight_mul
#print axioms AlgebraicNormality.RadicalDigits.weight_pow

end AlgebraicNormality.RadicalDigits
