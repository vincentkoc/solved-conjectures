import ThetaNegativeRunScales

/-! The extremal exponential scale in one or several prescribed consecutive odd denominators. -/
namespace Arxiv.«2501.03234».ThetaNegativePeakScales
open Filter Real ThetaNegativeRunBudget
open scoped Topology
noncomputable section
def W (X : ℕ) := L X/T X

theorem room {ε : ℝ} (he : 0<ε) (B C : ℝ) (hB : 0≤B) (hC : 0≤C) :
    ∀ᶠ X : ℕ in atTop,B*T X+C≤ε*W X := by
  have h := L_top.eventually ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<ε/(B+C+1) by positivity))
  filter_upwards [h,L_top.eventually_ge_atTop 1,T_top.eventually_ge_atTop 1] with X hx hl ht
  change ‖(T X)^(2:ℝ)‖≤ε/(B+C+1)*‖(L X)^(1:ℝ)‖ at hx
  rw [rpow_one,rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by linarith)] at hx
  have hpos : 0<B+C+1 := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos] at hx
  dsimp only [W];rw [←mul_div_assoc,le_div_iff₀ (by linarith : 0<T X)]
  nlinarith only [hx,sq_nonneg (T X),mul_nonneg hC (mul_nonneg (by linarith : 0≤T X) (by linarith : 0≤T X-1))]

theorem peak_gain {a K η : ℝ} (ha : 1<a) (hη : 0<η) (hk : η<K*log a) :
    ∀ᶠ X : ℕ in atTop,∀ n : ℕ,1<n → n≤2*X →
      1+16*(1+log n)^2+4*exp (η*W X)≤a^(⌊K*W X⌋₊) := by
  have hlog := log_pos ha
  filter_upwards [room hη 2 (log 145) (by norm_num) (by positivity),
    room (sub_pos.mpr hk) 0 (log 5+log a) (by norm_num) (by positivity),
    L_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with X h₁ h₂ hl hX n hn hx
  have hL : 0<L X := by linarith
  have hlogs : 1+log n≤3*L X := by
    have h := log_le_log (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)) (show (n:ℝ)≤2*(X:ℝ) by exact_mod_cast hx)
    rw [log_mul (by norm_num) (by positivity)] at h
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change 1≤log X at hl;dsimp [L];linarith
  have hsq := pow_le_pow_left₀ (show 0≤1+log n by have := log_nonneg (by exact_mod_cast hn.le : (1:ℝ)≤n);linarith) hlogs 2
  have hx₁ : 145*(L X)^2≤exp (η*W X) := by
    calc _ = exp (2*T X+log 145) := by rw [exp_add,exp_log (by norm_num),show 2*T X=T X+T X by ring,exp_add];simp only [T,exp_log hL];ring
         _ ≤ _ := exp_le_exp.mpr h₁
  have hx₂ : 5*exp (η*W X)≤a^⌊K*W X⌋₊ := by
    have ha' : 0<a := lt_trans zero_lt_one ha
    rw [←exp_log (show (0:ℝ)<5 by norm_num),←exp_add,←rpow_natCast,rpow_def_of_pos ha',exp_le_exp]
    have hF := Nat.lt_floor_add_one (K*W X)
    nlinarith only [h₂,mul_le_mul_of_nonneg_right hF.le hlog.le]
  exact le_trans (by nlinarith only [hx₁,hsq,one_le_pow₀ hl (n:=2)] : 1+16*(1+log n)^2+4*exp (η*W X)≤5*exp (η*W X)) hx₂

#print axioms peak_gain
end
end Arxiv.«2501.03234».ThetaNegativePeakScales
