import Mathlib

/-! A finite one-sided moment inequality tested at a lower support bound.
It only requires the top odd moment and the mean. -/

open Finset

namespace Erdos510OneSidedOddMoments

def moment {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ s, p x * (f x)^k

theorem pointwise (x b : ℝ) (hb : 0 ≤ b) (h : -b ≤ x) (r : ℕ) :
    0 ≤ (x-b)*(x^(2*r)-b^(2*r)) := by
  have ax : |x|^(2*r)=x^(2*r) := by
    rw [pow_mul,pow_mul,sq_abs]
  by_cases le : x ≤ b
  · have ha : |x| ≤ b := abs_le.mpr ⟨h,le⟩
    have e := pow_le_pow_left₀ (abs_nonneg x) ha (2*r)
    rw [ax] at e
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr e)
  · have bx := le_of_not_ge le
    exact mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr (pow_le_pow_left₀ hb bx _))

theorem one_sided {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (mass : ∑ x ∈ s,p x = 1)
    (center : ∑ x ∈ s,p x * f x = 0) (b : ℝ) (hb : 0 ≤ b)
    (support : ∀ x ∈ s, -b ≤ f x) (r : ℕ) :
    b * moment s p f (2*r) ≤ b^(2*r+1) + moment s p f (2*r+1) := by
  have h := sum_nonneg (s:=s) (fun x hx => mul_nonneg (hp x hx) (pointwise _ _ hb (support x hx) r))
  have expand (x : ι) :
      p x*((f x-b)*((f x)^(2*r)-b^(2*r))) =
      p x*(f x)^(2*r+1) - b*(p x*(f x)^(2*r)) -
      b^(2*r)*(p x*f x) + b^(2*r+1)*p x := by rw [pow_succ,pow_succ]; ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,mass,center,mul_zero,mul_one,sub_zero] at h
  unfold moment
  linarith only [h]

theorem even_cap_of_odd_zero {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (mass : ∑ x ∈ s,p x = 1)
    (center : ∑ x ∈ s,p x * f x = 0) {b : ℝ} (hb : 0 < b)
    (support : ∀ x ∈ s,-b ≤ f x) (r : ℕ) (zero : moment s p f (2*r+1)=0) :
    moment s p f (2*r) ≤ b^(2*r) := by
  have h := one_sided s p f hp mass center b hb.le support r
  rw [zero,add_zero,pow_succ,mul_comm (b^(2*r))] at h
  exact le_of_mul_le_mul_left h hb

end Erdos510OneSidedOddMoments
