import ThetaPrimeSupportScale

/-! A rational box of side exp(sqrt(log p)/8192) uses less than half the prime-support budget. -/
namespace Arxiv.«2501.03234».ThetaRationalBoxScale
open Real Filter ThetaPrimeSupportScale
noncomputable section

def width (p : ℕ) := ⌊exp (scale p/4)⌋₊

theorem bounds : ∀ᶠ p : ℕ in atTop,width p<p ∧
    4*(width p:ℝ)^2*log ((p:ℝ)^3)≤capacity p/2 := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_ge_atTop (2048*6000000000),eventually_ge_atTop (1:ℕ)] with p h hp
  change 2048*6000000000≤√(log (p:ℝ)) at h
  let a := scale p
  have ha : 6000000000≤a := by dsimp [a,scale];linarith only [h]
  have hL : log (p:ℝ)=(2048*a)^2 := by
    dsimp [a,scale]
    rw [show 2048*(√(log (p:ℝ))/2048)=√(log (p:ℝ)) by ring,Real.sq_sqrt (log_nonneg (by exact_mod_cast hp))]
  have hlarge : 24*log (p:ℝ)≤exp (a/2) := by
    have h₃ := pow_div_factorial_le_exp (a/2) (by linarith : 0≤a/2) 3
    norm_num at h₃
    rw [hL]
    nlinarith only [h₃,mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have hw : (width p:ℝ)≤exp (a/4) := Nat.floor_le (exp_pos _).le
  have hw₂ : (width p:ℝ)^2≤exp (a/2) := by
    apply (pow_le_pow_left₀ (by positivity) hw 2).trans_eq
    rw [sq,←exp_add];congr 1;ring
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  constructor
  · have hs : a/4<log (p:ℝ) := by rw [hL];nlinarith only [ha,sq_nonneg (a-1)]
    have hx := hw.trans_lt ((exp_lt_exp.mpr hs).trans_eq (exp_log hp'))
    exact_mod_cast hx
  · rw [log_pow]
    change _ ≤ exp a/2
    have he : exp a=exp (a/2)*exp (a/2) := by rw [←exp_add];congr 1;ring
    rw [he]
    have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp)
    nlinarith only [mul_le_mul_of_nonneg_right hw₂ hl,mul_le_mul_of_nonneg_left hlarge (exp_pos (a/2)).le]

#print axioms bounds
end
end Arxiv.«2501.03234».ThetaRationalBoxScale
