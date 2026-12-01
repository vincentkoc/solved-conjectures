import Mathlib

/-! Secants of an odd monomial from a fixed endpoint are convex, including
at the endpoint. Integrating its even derivative avoids division by zero. -/

open Set MeasureTheory intervalIntegral

namespace Erdos510OddSecantConvexity

noncomputable def secant (r : ℕ) (b x : ℝ) : ℝ :=
  (2*(r:ℝ)+1)* ∫ t in (0:ℝ)..1, ((x+b)*t-b)^(2*r)

theorem secant_identity (r : ℕ) (b x : ℝ) :
    (x+b)*secant r b x=x^(2*r+1)+b^(2*r+1) := by
  unfold secant
  rw [mul_left_comm]
  have sub := intervalIntegral.mul_integral_comp_mul_add (a:=0) (b:=1)
    (f:=fun y : ℝ => y^(2*r)) (x+b) (-b)
  simp only [mul_zero,mul_one,← sub_eq_add_neg,zero_sub,add_sub_cancel_right] at sub
  rw [sub,integral_pow]
  have oddpow : (-b)^(2*r+1) = -b^(2*r+1) := (show Odd (2*r+1) from ⟨r,rfl⟩).neg_pow _
  rw [oddpow]
  push_cast
  field_simp
  ring

theorem convex_secant (r : ℕ) (b : ℝ) : ConvexOn ℝ Set.univ (secant r b) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul,secant]
  have integrable (x : ℝ) : IntervalIntegrable (fun t : ℝ => ((x+b)*t-b)^(2*r)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have point (t : ℝ) :
      (((u*x+v*y)+b)*t-b)^(2*r) ≤ u*((x+b)*t-b)^(2*r)+v*((y+b)*t-b)^(2*r) := by
    have eq : ((u*x+v*y)+b)*t-b = u*((x+b)*t-b) + v*((y+b)*t-b) := by
      linear_combination (b-b*t)*huv
    rw [eq]
    exact (show Even (2*r) from ⟨r,by omega⟩).convexOn_pow.2 (Set.mem_univ _)
      (Set.mem_univ _) hu hv huv
  have h := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one' ℝ)
    (integrable (u*x+v*y)) (((integrable x).const_mul u).add ((integrable y).const_mul v))
    (fun t _ => point t)
  rw [intervalIntegral.integral_add ((integrable x).const_mul u) ((integrable y).const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(r:ℝ)+1 by positivity)]

end Erdos510OddSecantConvexity
