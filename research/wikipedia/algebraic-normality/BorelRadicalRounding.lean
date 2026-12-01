import BorelRadicalDigitPrefix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Ring.Abs

/-! A radix truncation of a positive irrational radical lies just below an integer power. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

theorem power_round_error (u : ℝ) (hu : 0 ≤ u) (d : ℕ) :
    u^d - (⌊u⌋₊ : ℝ)^d ≤ (d : ℝ) * u^(d-1) := by
  have hlo := Nat.floor_le hu
  have hhi := Nat.lt_floor_add_one u
  have h := abs_pow_sub_pow_le u (⌊u⌋₊ : ℝ) d
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hlo _)),
    abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg hu,
    abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hlo] at h
  calc
    _ ≤ (u - ⌊u⌋₊) * d * u^(d-1) := h
    _ ≤ 1 * d * u^(d-1) := by gcongr; linarith
    _ = _ := by ring

theorem radical_rounding {b q a d C : ℕ} {x : ℝ} (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (hx : 0 < x) (hi : Irrational x) (ha : (q : ℝ) * x^d = a)
    (hC : (q : ℝ) * d * x^(d-1) ≤ (b : ℝ)^C) (N : ℕ) :
    q * (scaledFloor b x N)^d < a * b^(d*N) ∧
      a * b^(d*N) ≤ q * (scaledFloor b x N)^d + b^((d-1)*N+C) := by
  let u := (b : ℝ)^N * x
  let M := scaledFloor b x N
  have hu : 0 < u := by dsimp [u]; positivity
  have hm : (M : ℝ) ≤ u := Nat.floor_le hu.le
  have hiu : Irrational u := by
    have hp : (b^N : ℕ) ≠ 0 := pow_ne_zero _ (by omega)
    simpa [u] using (irrational_natCast_mul_iff.mpr ⟨hp, hi⟩)
  have hs : (M : ℝ) < u := lt_of_le_of_ne hm (hiu.ne_nat M).symm
  have eq : (q : ℝ)*u^d = (a : ℝ)*(b : ℝ)^(d*N) := by
    dsimp [u]
    rw [mul_pow, ← pow_mul, Nat.mul_comm N d, ← ha]
    ring
  change q * M^d < a*b^(d*N) ∧ a*b^(d*N) ≤ q*M^d + b^((d-1)*N+C)
  constructor
  · exact_mod_cast (show (q : ℝ) * (M : ℝ)^d < a*(b : ℝ)^(d*N) by
      rw [← eq]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs (Nat.cast_nonneg _) hd.ne') (by positivity))
  · have err : u^d - (M : ℝ)^d ≤ d*u^(d-1) := power_round_error u hu.le d
    have hh := mul_le_mul_of_nonneg_left err (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have bound : (q : ℝ)*(d*u^(d-1)) ≤ (b : ℝ)^((d-1)*N+C) := by
      dsimp [u]
      rw [mul_pow, ← pow_mul, Nat.mul_comm N (d-1), pow_add]
      calc
        _ = (b : ℝ)^((d-1)*N) * (q*d*x^(d-1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
    have near : (a : ℝ)*(b : ℝ)^(d*N) ≤ q*(M : ℝ)^d + (b : ℝ)^((d-1)*N+C) := by
      rw [← eq]
      linarith [hh.trans bound]
    exact_mod_cast near

#print axioms AlgebraicNormality.RadicalDigits.power_round_error
#print axioms AlgebraicNormality.RadicalDigits.radical_rounding

end AlgebraicNormality.RadicalDigits
