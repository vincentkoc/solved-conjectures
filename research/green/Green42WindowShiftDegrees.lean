import Mathlib

/-! Centering a shift on a finite interval gives the sharp half coefficient
in the first variation of its autocorrelation. -/

open Finset

namespace Green42WindowShiftDegrees

def degree (N j i : ℕ) : ℝ :=
  (if j ≤ i then 1 else 0) + (if i+j < N then 1 else 0)

noncomputable def centre (N j : ℕ) : ℝ := if 2*j ≤ N then 3/2 else 1/2

theorem centered_abs (N j i : ℕ) :
    |degree N j i - centre N j| = 1/2 := by
  unfold degree centre
  split_ifs <;> norm_num <;> omega

theorem centered_sq (N j i : ℕ) :
    (degree N j i-centre N j)^2 = 1/4 := by
  have h := congrArg (fun x : ℝ => x^2) (centered_abs N j i)
  norm_num [sq_abs] at h ⊢
  exact h

theorem cross_bound (N j : ℕ) (u : ℕ → ℝ) (hu : ∑ i ∈ range N, u i = 0) :
    4*(∑ i ∈ range N, degree N j i*u i)^2 ≤ (N:ℝ)*∑ i ∈ range N, (u i)^2 := by
  have eq : (∑ i ∈ range N, (degree N j i-centre N j)*u i) =
      ∑ i ∈ range N, degree N j i*u i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib,← mul_sum,hu,mul_zero,sub_zero]
  have sq : (∑ i ∈ range N,(degree N j i-centre N j)^2) = (N:ℝ)/4 := by
    calc _ = ∑ _i ∈ range N,(1/4:ℝ) := sum_congr rfl fun i _ => centered_sq N j i
         _ = _ := by simp; ring
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun i => degree N j i-centre N j) u
  rw [eq,sq] at h
  linarith

def direction (i : ℕ) : ℝ := if i=0 ∨ i=3 then -1 else 1

theorem quarter_shift_sharp :
    (∑ i ∈ range 4, direction i) = 0 ∧
    (∑ i ∈ range 4, (direction i)^2) = 4 ∧
    (∑ i ∈ range 4, degree 4 1 i*direction i) = 2 := by
  norm_num [sum_range_succ,direction,degree]

end Green42WindowShiftDegrees
