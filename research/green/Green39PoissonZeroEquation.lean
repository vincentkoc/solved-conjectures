import Mathlib

/-! # A zero-event estimate from the probability generating function

For a count Z use g(t) = E[(1-t)^Z]. Its endpoint is the mass at zero.
Controlling the error in the Poisson differential equation controls this endpoint.
-/

open Real Set

namespace Green39PoissonZeroEquation

theorem endpoint {g v : ℝ → ℝ} {μ M : ℝ} (rate : 0≤μ) (start : g 0=1)
    (smooth : ∀ t∈Icc (0:ℝ) 1, HasDerivAt g (v t) t)
    (error : ∀ t∈Icc (0:ℝ) 1, |v t+μ*g t|≤M) :
    |g 1-exp (-μ)|≤M := by
  let f := fun t => exp (μ*t)*g t
  let d := fun t => exp (μ*t)*(v t+μ*g t)
  have hf (t) (ht : t∈Icc (0:ℝ) 1) : HasDerivWithinAt f (d t) (Icc 0 1) t := by
    have a := (((hasDerivAt_id t).const_mul μ).exp).mul (smooth t ht)
    apply HasDerivAt.hasDerivWithinAt
    rw [show d t=exp (μ*t)*(μ*1)*g t+exp (μ*t)*v t by dsimp [d];ring]
    exact a
  have bound (t) (ht : t∈Icc (0:ℝ) 1) : ‖d t‖≤exp μ*M := by
    rw [Real.norm_eq_abs,show d t=exp (μ*t)*(v t+μ*g t) from rfl,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul _ (error t ht) (abs_nonneg _) (exp_pos μ).le
    exact exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left ht.2 rate)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf bound (convex_Icc ..)
    (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1)) (right_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))
  simp only [f,mul_one,mul_zero,exp_zero,start,sub_zero,Real.norm_eq_abs,
    abs_one] at h
  have eq : exp μ*(g 1-exp (-μ))=exp μ*g 1-1 := by rw [mul_sub,← exp_add];simp
  rwa [← eq,abs_mul,abs_of_pos (exp_pos _),mul_le_mul_iff_right₀ (exp_pos _)] at h

#print axioms endpoint

end Green39PoissonZeroEquation
