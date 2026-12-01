import Mathlib

/-! # perturbing the probability bounds at two adjacent integer cutoffs -/

open scoped Pointwise

namespace Green51CriticalCubicParity

theorem perturbed_rate (x u y : ℝ) (xu : |x-u| ≤ y) (hx : 0 ≤ x) (xx : x ≤ 1)
    (hu : 0 ≤ u) (uu : u ≤ 1) :
    u-u^2/2-2*y ≤ x*(1-y)-x^2/2 := by
  have pos : 0 ≤ y := (abs_nonneg _).trans xu
  have lo := (abs_le.mp xu).1
  have f : 0 ≤ 1-(x+u)/2 := by linarith
  have h := mul_le_mul_of_nonneg_right lo f
  nlinarith only [h,mul_nonneg pos (add_nonneg hx hu),mul_nonneg pos (sub_nonneg.mpr xx)]

theorem finite_shift (q n L A : ℕ) (u : ℝ) (hq : 2 ≤ q) (hn : n ≤ q)
    (hA : A=q*(q-1)) (hL : (L:ℝ)=u*(q:ℝ)^2-n) (hu : 0 ≤ u) (uu : u ≤ 1/2) :
    u-u^2/2-4/(q:ℝ) ≤ ((L:ℝ)/A)*(1-(q:ℝ)/A)-((L:ℝ)/A)^2/2 := by
  have qr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℝ) := by linarith
  have nq : (n:ℝ) ≤ q := by exact_mod_cast hn
  have ar : (A:ℝ) = (q:ℝ)*((q:ℝ)-1) := by
    rw [hA,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  have ap : 0 < (A:ℝ) := by rw [ar];exact mul_pos qp (by linarith)
  have diff : (L:ℝ)/A-u = (u*q-n)/A := by
    rw [hL]
    field_simp [ap.ne']
    rw [ar]
    ring
  have close : |(L:ℝ)/A-u| ≤ (q:ℝ)/A := by
    rw [diff,abs_div,abs_of_pos ap]
    apply div_le_div_of_nonneg_right _ ap.le
    rw [abs_le]
    constructor
    · linarith [mul_nonneg hu qp.le]
    · nlinarith only [mul_nonneg (by linarith : 0 ≤ 1-u) qp.le,show 0 ≤ (n:ℝ) by positivity]
  have small : (L:ℝ)/A ≤ 1 := by
    rw [div_le_one ap,hL,ar]
    nlinarith only [mul_nonneg (sub_nonneg.mpr uu) (sq_nonneg (q:ℝ)),
      mul_nonneg qp.le (sub_nonneg.mpr qr),show 0 ≤ (n:ℝ) by positivity]
  have y : (q:ℝ)/A ≤ 2/q := by
    rw [div_le_div_iff₀ ap qp,ar]
    nlinarith only [mul_nonneg qp.le (sub_nonneg.mpr qr)]
  have h := perturbed_rate _ u _ close (div_nonneg (by positivity) ap.le) small hu (by linarith)
  rw [show (4:ℝ)/q=2*(2/(q:ℝ)) by ring]
  linarith only [h,y]

theorem twice_le_pow (m : ℕ) : 2*m ≤ 2^m := by
  cases m with
  | zero => decide
  | succ m =>
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.perturbed_rate
#print axioms Green51CriticalCubicParity.finite_shift
#print axioms Green51CriticalCubicParity.twice_le_pow
