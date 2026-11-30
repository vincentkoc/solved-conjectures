import Mathlib

/-! # A finite characteristic-function bound for rare binary marks -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Complex
open scoped Topology

theorem unit_pow_dist {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (m : ℕ) :
    ‖x^m-y^m‖≤(m:ℝ)*‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := norm_add_le ((x^m-y^m)*x) (y^m*(x-y))
    have yp : ‖y^m‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hy
    have dx := mul_le_mul_of_nonneg_left hx (norm_nonneg (x^m-y^m))
    have dy := mul_le_mul_of_nonneg_right yp (norm_nonneg (x-y))
    rw [show (x^m-y^m)*x+y^m*(x-y)=x^(m+1)-y^(m+1) by ring,norm_mul,norm_mul] at h
    push_cast; linarith

theorem rare_factor {u : ℂ} (hu : ‖u‖≤1) {q : ℝ} (lo : 0≤ q) (hi : q≤1) :
    ‖1+(q:ℂ)*(u-1)‖≤1 ∧ ‖cexp ((q:ℂ)*(u-1))‖≤1 ∧ ‖(q:ℂ)*(u-1)‖≤2*q := by
  have qn : ‖(q:ℂ)‖=q := by simp [abs_of_nonneg lo]
  have sn : ‖((1-q:ℝ):ℂ)‖=1-q := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi)]
  have h := norm_add_le ((q:ℂ)*u) ((1-q:ℝ):ℂ)
  rw [norm_mul,qn,sn] at h
  have id : (q:ℂ)*u+((1-q:ℝ):ℂ)=1+(q:ℂ)*(u-1) := by push_cast;ring
  rw [id] at h
  refine ⟨by nlinarith [mul_nonneg lo (sub_nonneg.mpr hu)],?_,?_⟩
  · rw [Complex.norm_exp,Real.exp_le_one_iff]
    have re := (Complex.re_le_norm u).trans hu
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos lo (sub_nonpos.mpr re)
  · rw [norm_mul,qn]
    have two := norm_sub_le u 1
    rw [norm_one] at two
    nlinarith [mul_nonneg lo (show 0≤2-‖u-1‖ by linarith)]

theorem approximation {u : ℂ} (hu : ‖u‖≤1) {q : ℝ} (lo : 0≤ q) (hi : q≤1/2) (m : ℕ) :
    ‖(1+(q:ℂ)*(u-1))^m-cexp ((m:ℂ)*(q:ℂ)*(u-1))‖≤4*m*q^2 := by
  let z := (q:ℂ)*(u-1)
  obtain ⟨hx,hy,hz⟩ := rare_factor hu lo (by linarith : q≤1)
  have small : ‖z‖≤1 := hz.trans (by linarith)
  have exp := Complex.norm_exp_sub_one_sub_id_le small
  have e : ‖1+z-cexp z‖=‖cexp z-1-z‖ := by
    rw [show 1+z-cexp z= -(cexp z-1-z) by ring,norm_neg]
  have dist := unit_pow_dist hx hy m
  change ‖(1+z)^m-(cexp z)^m‖≤(m:ℝ)*‖1+z-cexp z‖ at dist
  rw [← Complex.exp_nat_mul,e] at dist
  change ‖(1+z)^m-cexp _‖≤_
  rw [mul_assoc]
  have sq : ‖z‖^2≤(2*q)^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr (exp.trans sq))]

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.unit_pow_dist
#print axioms Green51GaussianPlaneWindow.rare_factor
#print axioms Green51GaussianPlaneWindow.approximation
