import Mathlib

/-! # The centered exponential phase and its quadratic limit -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Finset Complex
open scoped Topology

theorem third_error {z : ℂ} (small : ‖z‖≤1) :
    ‖cexp z-1-z-z^2/2‖≤‖z‖^3 := by
  have h := Complex.exp_bound small (by norm_num : 0<3)
  have poly : (∑ m∈range 3,z^m/m.factorial)=1+z+z^2/2 := by
    simp [sum_range_succ,Nat.factorial]
  rw [poly] at h
  rw [show cexp z-1-z-z^2/2=cexp z-(1+z+z^2/2) by ring]
  refine h.trans ?_
  norm_num [Nat.factorial]
  nlinarith [pow_nonneg (norm_nonneg z) 3]

noncomputable def phase (t s : ℝ) : ℂ := ((t/s:ℝ):ℂ)*I

theorem phase_norm (t : ℝ) {s : ℝ} (pos : 0< s) : ‖phase t s‖=|t|/s := by
  rw [phase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos pos]

theorem centered_phase_error (t : ℝ) {s : ℝ} (pos : 0< s) (room : |t|≤ s) :
    ‖(s:ℂ)^2*(cexp (phase t s)-1-phase t s)+(t:ℂ)^2/2‖≤|t|^3/s := by
  let z := phase t s
  have small : ‖z‖≤1 := by rw [show ‖z‖=|t|/s from phase_norm _ pos];exact (div_le_one pos).mpr room
  have nz : (s:ℂ)≠0 := by exact_mod_cast pos.ne'
  have sq : (s:ℂ)^2*z^2= -(t:ℂ)^2 := by dsimp [z,phase];push_cast;rw [mul_pow,Complex.I_sq];field_simp
  have id : (s:ℂ)^2*(cexp z-1-z)+(t:ℂ)^2/2=(s:ℂ)^2*(cexp z-1-z-z^2/2) := by linear_combination sq/2
  change ‖(s:ℂ)^2*(cexp z-1-z)+(t:ℂ)^2/2‖≤_
  rw [id,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  calc
    _ ≤ s^2*‖z‖^3 := mul_le_mul_of_nonneg_left (third_error small) (sq_nonneg _)
    _ = _ := by rw [show ‖z‖=|t|/s from phase_norm _ pos];field_simp

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.third_error
#print axioms Green51GaussianPlaneWindow.phase_norm
#print axioms Green51GaussianPlaneWindow.centered_phase_error
