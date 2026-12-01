import SquareRootShiftSign
import SquareRootEncodingWidths

/-! The scale required by the first differing moment is polynomial in the original bit precision. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real RadicalSeparation BitstringEncoding Computability

theorem gap_units {a b : List ℕ} {r H T : ℕ} (hT : 0<T)
    (width : ∀ m ∈ a++b, m ≤ H) (lower : ∀ j < r, moment a j = moment b j)
    (different : moment a r ≠ moment b r) (height : 2*(a.length+b.length)*H^(r+1) ≤ T)
    (lt : rootSum (translate T b)<rootSum (translate T a)) :
    1 ≤ (rootSum (translate T a)-rootSum (translate T b)) * (2*(4*T)^r : ℕ) := by
  have g := (translated_sign_gap hT width lower different height).2
  rw [abs_of_pos (sub_pos.mpr lt)] at g
  have sq : 1 ≤ √(T:ℝ) := by
    simpa using (Real.sqrt_le_sqrt (by exact_mod_cast hT : (1:ℝ) ≤ T))
  have c := (coeff_size r).1
  have bnd : (1/4:ℝ)^r/2 ≤ (rootSum (translate T a)-rootSum (translate T b))*(T:ℝ)^r := by
    apply le_trans _ g
    exact div_le_div_of_nonneg_right (c.trans (le_mul_of_one_le_left (abs_nonneg _) sq)) (by norm_num)
  have scaled := mul_le_mul_of_nonneg_right bnd (by positivity : 0 ≤ 2*(4:ℝ)^r)
  have unit : (1/4:ℝ)^r/2 * (2*4^r) = 1 := by
    rw [div_pow]; field_simp; simp
  rw [unit] at scaled
  push_cast
  rw [mul_pow]
  linarith only [scaled]

private theorem length_le_bits (a : List ℕ) : a.length ≤ (bitEncode a).length := by
  induction a with
  | nil => simp
  | cons x a ih => rw [cons_width,List.length_cons]; omega

theorem total_length_le_bits (a b : List ℕ) : a.length+b.length ≤ inputBits a b := by
  rw [pair_width]
  have ha := length_le_bits a
  have hb := length_le_bits b
  omega

theorem scale_le_square {T r L : ℕ} (hT : T ≤ 2^L) (hr : r ≤ L) :
    2*(4*T)^r ≤ 2^((L+1)^2) := by
  have h : 4*T ≤ 2^(2+L) := by simpa [pow_add] using Nat.mul_le_mul_left 4 hT
  calc
    _ ≤ 2 * (2^(2+L))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = 2^(1+(2+L)*r) := by rw [pow_add 2 1, pow_mul, pow_one]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [Nat.mul_le_mul_left (2+L) hr]

#print axioms PolyTime.RadicalShift.gap_units
#print axioms PolyTime.RadicalShift.scale_le_square

end PolyTime.RadicalShift
