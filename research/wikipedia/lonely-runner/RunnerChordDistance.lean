import RunnerFourierBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Jordan's inequality compares distance to the antipode with the chord of a runner. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

theorem arc_chord (t : Circle) : 4*dist t 0 ≤ ‖fourier 1 t-1‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    change 4*dist (x:Circle) 0≤‖fourier 1 (x:Circle)-1‖
    let y := x-(round x:ℝ)
    have hy : |y|≤1/2 := abs_sub_round x
    have e : (y:Circle)=(x:Circle) := by
      change ((x-(round x:ℝ):ℝ):Circle)=(x:Circle)
      have hz : (((round x:ℤ):ℝ):Circle)=0 := (AddCircle.coe_eq_zero_iff (p:=1)).2 ⟨round x,by simp⟩
      rw [AddCircle.coe_sub,hz,sub_zero]
    rw [distance_formula,← e,fourier_coe_apply]
    change 4*|y|≤‖Complex.exp (2*Real.pi*Complex.I*(1:ℤ)*(y:ℂ)/1)-1‖
    have hex : (2*Real.pi*Complex.I*(1:ℤ)*(y:ℂ)/1:ℂ)=Complex.I*((2*Real.pi*y:ℝ):ℂ) := by
      push_cast
      ring
    rw [hex,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    rw [show 2*Real.pi*y/2=Real.pi*y by ring]
    have hpi := Real.pi_pos
    have hsmall : |Real.pi*y|≤Real.pi/2 := by
      rw [abs_mul,abs_of_pos hpi]
      linarith [mul_le_mul_of_nonneg_left hy hpi.le]
    have hsin := Real.mul_abs_le_abs_sin hsmall
    rw [abs_mul,abs_of_pos hpi,show 2/Real.pi*(Real.pi*|y|)=2*|y| by field_simp] at hsin
    linarith

theorem half_chord (t : Circle) (v : ℤ) : 4*(1/2-dist (v • t) 0) ≤ ‖1+fourier v t‖ := by
  let p : Circle := ((1/2:ℝ):Circle)
  have hp : dist p 0=(1/2:ℝ) := by
    dsimp [p]
    rw [dist_zero_right,AddCircle.norm_half_period_eq]
    norm_num
  have hpχ : fourier 1 p= -1 := by
    change fourier 1 ((1/2:ℝ):Circle)= -1
    rw [fourier_coe_apply]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  have ht := arc_chord (p+(v • t))
  have phase : fourier 1 (p+(v • t))= -(fourier v t) := by
    rw [fourier_one,AddCircle.toCircle_add, Circle.coe_mul,← fourier_one, hpχ]
    simp [fourier_apply]
  rw [phase,show -(fourier v t)-1= -(1+fourier v t) by ring,norm_neg] at ht
  have triangle := dist_triangle p (p+(v • t)) 0
  have hd : dist p (p+(v • t))=dist (v • t) 0 := by simp [dist_eq_norm]
  rw [hp,hd] at triangle
  linarith

#print axioms LonelyRunnerConjecture.HalfScale.half_chord

end LonelyRunnerConjecture.HalfScale
