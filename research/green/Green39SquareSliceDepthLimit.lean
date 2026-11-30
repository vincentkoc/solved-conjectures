import Green39ScaledGapMoments
import Green39CouponWindowScale

/-! # Error estimates on the literal square-root slice -/

open Filter Real Green39UniformSpacingApproximation
open scoped Topology

namespace Green39SquareSliceDepthLimit

/-- Multiplying the spacing exponent by the sample size changes it by at most
four divided by the sample size, throughout a square-root slice. -/
theorem slope {p k : ℕ} (kp : 2 ≤ k) (lo : k^2 ≤ p) (hi : p < (k+1)^2) :
    0 ≤ 1-(k:ℝ)*(k-1:ℕ)/(p-1:ℕ) ∧ 1-(k:ℝ)*(k-1:ℕ)/(p-1:ℕ) ≤ 4/k := by
  have pp : 1 < p := by nlinarith
  have nn : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have pn : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pp)
  have lower : (k:ℝ)^2 ≤ p := by exact_mod_cast lo
  have upper : (p:ℝ) ≤ (k:ℝ)^2+2*k := by exact_mod_cast (show p ≤ k^2+2*k by nlinarith)
  push_cast [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 1 ≤ p by omega)]
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one pn).mpr
    have : (2:ℝ) ≤ k := by exact_mod_cast kp
    nlinarith
  · have eqn : 1-(k:ℝ)*(k-1)/((p:ℝ)-1) = ((p:ℝ)-1-(k:ℝ)*(k-1))/(p-1) := by
      field_simp
    rw [eqn]
    apply (div_le_div_iff₀ pn nn).mpr
    have mult := mul_le_mul_of_nonneg_right upper nn.le
    have : (2:ℝ) ≤ k := by exact_mod_cast kp
    nlinarith [sq_nonneg ((k:ℝ)-1)]

/-- An envelope for the uniform spacing penalty. The hypothesis on the logarithm
ensures the requested slack and the sampled coordinates consume less than half the population. -/
theorem penalty_le {N K b : ℕ} {x h C : ℝ} (xp : 0 < x) (hn : 0 ≤ h) (cn : 0 ≤ C)
    (size : x^2/2 ≤ N) (sample : (K:ℝ) ≤ x)
    (budget : (b:ℝ)+K ≤ C*x*h) (fit : C*h ≤ x/4) :
    penalty N K b ≤ 8*C^2*h^2/x := by
  have xx := mul_le_mul_of_nonneg_right fit xp.le
  have roomf : (b:ℝ)+K < N := by nlinarith [sq_pos_of_pos xp]
  have room : b+K < N := by exact_mod_cast roomf
  have den : x^2/4 ≤ ((N-b-K:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show b≤N by omega),Nat.cast_sub (show K≤N-b by omega)]
    nlinarith
  have bn : (b:ℝ) ≤ C*x*h := by linarith [show 0 ≤ (K:ℝ) from Nat.cast_nonneg _]
  have num : (b:ℝ)*K*(b+K) ≤ (C*x*h)*x*(C*x*h) :=
    mul_le_mul (mul_le_mul bn sample (by positivity) (by positivity)) budget (by positivity) (by positivity)
  unfold penalty
  calc
    _ ≤ ((C*x*h)*x*(C*x*h))/((x^2/2)*(x^2/4)) := by
      apply div_le_div₀ (by positivity) num (by positivity) (mul_le_mul size den (by positivity) (by positivity))
    _ = _ := by field_simp; ring

#print axioms slope
#print axioms penalty_le

end Green39SquareSliceDepthLimit
