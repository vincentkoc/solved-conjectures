import Mathlib

/-! Integer characters on the unit interval and their real and imaginary parts. -/

open Complex MeasureTheory
open scoped ComplexConjugate Topology

namespace Green84UnitCharacters

noncomputable def wave (d : ℤ) (x : ℝ) : ℂ := Complex.exp ((d:ℂ)*(2*Real.pi*Complex.I)*x)

theorem wave_cont (d : ℤ) : Continuous (wave d) := by unfold wave; fun_prop

theorem wave_zero (x : ℝ) : wave 0 x=1 := by simp [wave]

theorem wave_argument (d : ℤ) (x : ℝ) :
    wave d x=Complex.exp (((2*Real.pi*d*x:ℝ):ℂ)*Complex.I) := by
  unfold wave
  congr 1
  push_cast
  ring

theorem wave_norm (d : ℤ) (x : ℝ) : ‖wave d x‖=1 := by
  rw [wave_argument,Complex.norm_exp_ofReal_mul_I]

theorem wave_re (d : ℤ) (x : ℝ) : (wave d x).re=Real.cos (2*Real.pi*d*x) := by
  rw [wave_argument,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]

theorem wave_im (d : ℤ) (x : ℝ) : (wave d x).im=Real.sin (2*Real.pi*d*x) := by
  rw [wave_argument,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]

theorem wave_mul (d j : ℤ) (x : ℝ) : wave d x*wave j x=wave (d+j) x := by
  rw [wave,wave,← Complex.exp_add,wave]
  congr 1
  push_cast
  ring

theorem wave_conj (d : ℤ) (x : ℝ) : conj (wave d x)=wave (-d) x := by
  simp only [wave_argument,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem wave_add_time (d : ℤ) (x y : ℝ) : wave d (x+y)=wave d x*wave d y := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_half (n : ℕ) : wave n (1/2)=(-1:ℂ)^n := by
  rw [wave]
  rw [show ((n:ℤ):ℂ)*(2*Real.pi*Complex.I)*((1/2:ℝ):ℂ)=
    (n:ℂ)*(Real.pi*Complex.I) by push_cast; ring,Complex.exp_nat_mul,Complex.exp_pi_mul_I]

theorem mean_wave (d : ℤ) : (∫ x in (0:ℝ)..1,wave d x) = if d=0 then 1 else 0 := by
  by_cases h : d=0
  · simp [h,wave_zero,intervalIntegral.integral_const]
  · let c : ℂ := (d:ℂ)*(2*Real.pi*Complex.I)
    have hc : c≠0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast h)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    change (∫ x in (0:ℝ)..1,Complex.exp (c*x))=_
    rw [integral_exp_mul_complex hc]
    simp [c,Complex.exp_int_mul_two_pi_mul_I,h]

end Green84UnitCharacters
