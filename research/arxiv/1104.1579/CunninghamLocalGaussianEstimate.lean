import CunninghamFiniteTransforms

/-! For a centered increment bounded by δ ≤ 1, replacement by a
Gaussian with the same variance costs at most 2 δ times the variance
in the characteristic function. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

private theorem phase_quadratic (tay : ImaginaryTaylor) (u : ℝ) :
    ‖phase u-(1+Complex.I*(u:ℂ)-(u:ℂ)^2/2)‖ ≤ |u|^3/6 := by
  have h := tay u 3
  norm_num [coeff,sum_range_succ,Complex.I_sq] at h
  convert h using 2
  ring

theorem transform_norm {A : Type*} [Fintype A] (w Y : A→ℝ) (wp : ∀ a,0≤w a)
    (one : ∑ a,w a=1) : ‖transform w Y‖≤1 := by
  apply (weighted_norm w wp _).trans
  simp [phase_norm,one]

theorem transform_quadratic {A : Type*} [Fintype A] (tay : ImaginaryTaylor)
    (w Y : A→ℝ) (wp : ∀ a,0≤w a) (one : ∑ a,w a=1) (zero : ∑ a,w a*Y a=0)
    {δ : ℝ} (bound : ∀ a,|Y a|≤δ) :
    ‖transform w Y-(1-(moment w Y 2:ℂ)/2)‖≤δ*moment w Y 2 := by
  let P (a : A) := 1+Complex.I*(Y a:ℂ)-(Y a:ℂ)^2/2
  have e : (∑ a,(w a:ℂ)*P a)=1-(moment w Y 2:ℂ)/2 := by
    have o := congrArg ((↑) : ℝ→ℂ) one
    have z := congrArg ((↑) : ℝ→ℂ) zero
    push_cast at o z ⊢
    have point (a : A) : (w a:ℂ)*P a=(w a:ℂ)+Complex.I*((w a:ℂ)*(Y a:ℂ))-
      ((w a:ℂ)*(Y a:ℂ)^2)/2 := by dsimp [P];ring
    simp only [point,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_div,o,z,mul_zero,add_zero,
      moment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [←e,transform,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (weighted_norm w wp _).trans
  rw [moment,mul_sum]
  apply sum_le_sum
  intro a _
  have hy := bound a
  have cube : |Y a|^3≤δ*(Y a)^2 := by
    rw [pow_succ, sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have rem := phase_quadratic tay (Y a)
  have r : ‖phase (Y a)-P a‖≤δ*(Y a)^2 := rem.trans (by linarith [pow_nonneg (abs_nonneg (Y a)) 3])
  apply (mul_le_mul_of_nonneg_left r (wp a)).trans_eq
  ring

theorem transform_gaussian {A : Type*} [Fintype A] (tay : ImaginaryTaylor)
    (w Y : A→ℝ) (wp : ∀ a,0≤w a) (one : ∑ a,w a=1) (zero : ∑ a,w a*Y a=0)
    {δ : ℝ} (dn : 0≤δ) (du : δ≤1) (bound : ∀ a,|Y a|≤δ) :
    ‖transform w Y-(Real.exp (-(moment w Y 2)/2):ℂ)‖≤2*δ*moment w Y 2 := by
  let v := moment w Y 2
  have vn : 0≤v := sum_nonneg fun a _ => mul_nonneg (wp a) (sq_nonneg _)
  have vu : v≤δ^2 := calc
    _ ≤ ∑ a,w a*δ^2 := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y a)) (bound a) 2) (wp a)
    _ = _ := by rw [←sum_mul,one,one_mul]
  have vd : v≤δ := vu.trans (by nlinarith [mul_nonneg dn (sub_nonneg.mpr du)])
  have expBound := Real.abs_exp_sub_one_sub_id_le (x:=-v/2) (by rw [abs_of_nonpos (by linarith)];linarith)
  have quad := transform_quadratic tay w Y wp one zero bound
  change ‖transform w Y-(1-(v:ℂ)/2)‖≤δ*v at quad
  have gauss : ‖(1-(v:ℂ)/2)-(Real.exp (-v/2):ℂ)‖≤δ*v := by
    rw [show (1-(v:ℂ)/2)-(Real.exp (-v/2):ℂ)=((- (Real.exp (-v/2)-1-(-v/2)):ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_neg]
    nlinarith [mul_le_mul_of_nonneg_right vd vn,sq_nonneg v]
  have tri := dist_triangle (transform w Y) (1-(v:ℂ)/2) (Real.exp (-v/2):ℂ)
  simp only [dist_eq_norm] at tri
  change ‖transform w Y-(Real.exp (-v/2):ℂ)‖≤2*δ*v
  linarith

#print axioms transform_gaussian
end
end CunninghamChain.OrbitMoments
