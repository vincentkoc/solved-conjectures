import SubprimeTwoRunExceptional

/-! The prime divisor forced by a cross signature with a short second run. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

theorem cross_divisor {n p : ℕ} (hp : 1<p)
    (h : (-1/2:ℚ)^n-15*(1/(p:ℚ))-(-1/2:ℚ)^n*(1/(p:ℚ))=0) :
    p=15*2^n+1 := by
  have hp' : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
  field_simp at h
  have he : ((p:ℚ)-1)*(-1/2:ℚ)^n=15 := by linear_combination h
  have hl : (0:ℚ)≤(p:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.le)
  have hh := congrArg abs he
  rw [abs_mul,abs_of_nonneg hl,abs_pow] at hh
  norm_num at hh
  have hpow : (1/2:ℚ)^n=1/(2:ℚ)^n := by rw [div_pow,one_pow]
  rw [hpow] at hh
  field_simp at hh
  exact_mod_cast (show (p:ℚ)=15*(2:ℚ)^n+1 by linarith only [hh])

theorem exceptional_left_divisor {n p : ℕ} (hp : 1<p)
    (h : characteristic ((-1/2)^n) (-1/2) (1/(p:ℚ)) 1 1 (1/3)=0) : p=15*2^n+1 := by
  apply cross_divisor hp
  have he := (exceptional_characteristic ((-1/2)^n) (1/(p:ℚ))).1
  rw [h, mul_zero] at he
  exact he.symm

theorem exceptional_right_divisor {n p : ℕ} (hp : 1<p)
    (h : characteristic ((-1/2)^n) (-1/2) (1/3) 1 1 (1/(p:ℚ))=0) : p=15*2^n+1 := by
  apply cross_divisor hp
  have he := (exceptional_characteristic ((-1/2)^n) (1/(p:ℚ))).2
  rw [h,mul_zero] at he
  exact he.symm

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.exceptional_left_divisor
#print axioms Arxiv.«1207.5099».TwoRun.exceptional_right_divisor
