import Green51InducedPatternScale

/-! # Exponential error at a shrinking normalized Fourier threshold -/

open scoped Pointwise

open Real Filter Topology
namespace Green51InducedSumsetUniversality
open scoped Classical

theorem lower_exponent {K a : ℝ} (kp : 0<K) {n s : ℕ} (sp : 0< s)
    (budget : (s:ℝ)^2≤K*(2:ℝ)^n) :
    (1/(16*K*(K+1)))*exp ((log 2/2-2*a)*n)≤
      ((exp (-a*n))^2/(16*K))*((2:ℝ)^n/s) := by
  let x := (n:ℝ)
  let T := exp ((log 2/2)*x)
  have pos : 0<T := exp_pos _
  have N : T^2=(2:ℝ)^n := by rw [pow_as_exp (by norm_num : (0:ℝ)<2),show T^2=exp (2*((log 2/2)*x)) from square_exp _];congr 1;dsimp [x];ring
  have sq : (s:ℝ)^2≤((K+1)*T)^2 := by
    rw [mul_pow,N]
    exact budget.trans (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg K,kp] : K≤(K+1)^2) (by positivity))
  have up := (sq_le_sq₀ (show (0:ℝ)≤ s by positivity) (mul_nonneg (by linarith) pos.le)).mp sq
  have half : T/(K+1)≤(2:ℝ)^n/s := by
    rw [div_le_div_iff₀ (show 0<K+1 by linarith) (show (0:ℝ)< s by exact_mod_cast sp),←N]
    calc T*(s:ℝ) ≤ T*((K+1)*T) := mul_le_mul_of_nonneg_left up pos.le
         _ = _ := by ring
  have result := mul_le_mul_of_nonneg_left half (show 0≤(exp (-a*n))^2/(16*K) by positivity)
  apply le_trans _ result
  have eq : exp ((log 2/2-2*a)*n)=exp (-a*n)^2*T := by
    dsimp [T,x];rw [square_exp,←exp_add];congr 1;ring
  rw [eq]
  exact le_of_eq (by field_simp)

theorem superexp_decay {b c : ℝ} (bp : 0<b) (cp : 0<c) :
    Tendsto (fun n : ℕ => 2*(2:ℝ)^n*exp (-c*exp (b*n))) atTop (𝓝 0) := by
  have v := (linear_ratio bp).const_mul (2*log 2)
  rw [mul_zero] at v
  have small := v.eventually (gt_mem_nhds cp)
  have up : ∀ᶠ n : ℕ in atTop,2*(2:ℝ)^n*exp (-c*exp (b*n))≤2*exp (-(log 2)*n) := by
    filter_upwards [small] with n h
    change (2*log 2)*((n:ℝ)/exp (b*n))<c at h
    rw [←mul_div_assoc,div_lt_iff₀ (exp_pos _)] at h
    rw [pow_as_exp (by norm_num : (0:ℝ)<2),mul_assoc,←exp_add]
    gcongr
    linarith only [h]
  have l : 0<log 2 := log_pos (by norm_num)
  have lim := (tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr l))).const_mul 2
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => by positivity) up

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.lower_exponent
#print axioms Green51InducedSumsetUniversality.superexp_decay
