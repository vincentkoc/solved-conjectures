import FormalConjectures.Wikipedia.SquareRootSum

/-! Separation after adjoining a real square root. The second branch also works when
the generator is dependent and the conjugate of the chosen nonzero value vanishes. -/
namespace PolyTime.RadicalSeparation

theorem quadratic_step {a b H : ℝ} {k : ℕ} (hH : 1 ≤ H) (hm : |a| + |b| ≤ H)
    (ha : a ≠ 0 → H ≤ |a| * H ^ k)
    (hn : a ^ 2 - b ^ 2 ≠ 0 → H ^ 2 ≤ |a ^ 2 - b ^ 2| * (H ^ 2) ^ k)
    (hs : a + b ≠ 0) : H ≤ |a + b| * H ^ (2 * k) := by
  have hpos : 0 < H := by linarith
  have fac : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  by_cases he : a - b = 0
  · have e : b = a := by linarith
    subst b
    have h := ha (by intro h; simp [h] at hs)
    have power : H ^ k ≤ H ^ (2 * k) := pow_le_pow_right₀ hH (by omega)
    rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      H ≤ |a| * H ^ k := h
      _ ≤ |a| * H ^ (2*k) := mul_le_mul_of_nonneg_left power (abs_nonneg _)
      _ ≤ 2 * |a| * H ^ (2*k) := by nlinarith [mul_nonneg (abs_nonneg a) (pow_nonneg hpos.le (2*k))]
  · have nz : a^2-b^2≠0 := fac ▸ mul_ne_zero hs he
    have h := hn nz
    rw [fac,abs_mul,←pow_mul] at h
    have le : |a-b| ≤ H := (abs_sub_le a 0 b).trans (by simpa using hm)
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (abs_nonneg (a+b)))
      (pow_nonneg hpos.le (2*k))
    exact (le_of_mul_le_mul_left (a := H) (by nlinarith [h.trans h']) hpos)

#print axioms PolyTime.RadicalSeparation.quadratic_step
end PolyTime.RadicalSeparation
