import ThetaCompositeMassOrder

/-! Sharp global exponential upper scale for the absolute original theta sum at odd integers. -/
namespace Arxiv.«2501.03234».ThetaCompositeExtremeUpper
open Filter Finset Real ThetaCompositeFourier ThetaNegativeRunBudget ThetaNegativePeakScales
open scoped Topology
noncomputable section

theorem mass_upper {b : ℝ} (hb : log 2<b) :
    ∀ᶠ n : ℕ in atTop,(gcdMass n:ℝ)/n ≤ exp (b*W n) := by
  have hl₂ : 0<log (2:ℝ) := by positivity
  have hb' : 0<b := hl₂.trans hb
  obtain ⟨δ,hδ,h₁⟩ := exists_between ((div_lt_one hb').mpr hb)
  have hd : 0<δ := (div_pos hl₂ hb').trans hδ
  have hmain : log 2/δ<b := (div_lt_iff₀ hd).mpr (by linarith only [(div_lt_iff₀ hb').mp hδ])
  let ε := (b-log 2/δ)/4
  have he : 0<ε := by dsimp [ε];linarith
  have small := L_top.eventually ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr h₁)).bound he)
  filter_upwards [small,L_top.eventually_gt_atTop 1,T_top.eventually_gt_atTop 0,
    T_top.eventually_ge_atTop (log (1+1/log 2)),eventually_ge_atTop 2] with n hsm hL hT hlg hn
  let y := (L n)^δ
  have hL' : 0<L n := by linarith
  have hy : 1<y := Real.one_lt_rpow hL hd
  have hmass : 0<(gcdMass n:ℝ)/n := by
    have H := ThetaCompositeFactorThreshold.factor_lower (n:=n) (by omega) (P:=2) (by norm_num) ∅ (by simp)
    exact zero_lt_one.trans_le (by simpa using H)
  rw [←log_le_log_iff hmass (exp_pos _),log_exp]
  apply (ThetaCompositeMassOrder.log_bound (by omega) hy).trans
  have hlog : log (1+log n/log 2)≤2*T n := by
    have h := log_le_log (by positivity : 0<1+L n/log 2)
      (show 1+L n/log 2≤(1+1/log 2)*L n by rw [add_mul,one_mul,one_div,inv_mul_eq_div];linarith)
    rw [log_mul (by positivity) hL'.ne'] at h
    change log (1+L n/log 2)≤log (1+1/log 2)+T n at h
    change log (1+L n/log 2)≤2*T n
    linarith only [h,hlg]
  have hreg : (y+1)*log (1+log n/log 2)≤4*y*T n := by
    have H := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤y+1)
    nlinarith only [H,mul_nonneg (by linarith : 0≤y-1) hT.le]
  change ‖(T n)^(2:ℝ)‖≤ε*‖(L n)^(1-δ)‖ at hsm
  rw [rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (rpow_nonneg hL'.le _)] at hsm
  have H := mul_le_mul_of_nonneg_left hsm (by positivity : 0≤(L n)^δ)
  rw [show (L n)^δ*(ε*(L n)^(1-δ))=ε*L n by rw [mul_left_comm,←rpow_add hL'];simp] at H
  have hreg' : 4*y*T n≤4*ε*W n := by
    dsimp only [W];rw [←mul_div_assoc,le_div_iff₀ hT]
    change y*(T n)^2≤ε*L n at H;nlinarith only [H]
  have hlogy : log y=δ*T n := log_rpow hL' _
  rw [hlogy]
  change (y+1)*log (1+log n/log 2)+log 2/(δ*T n)*L n≤b*W n
  have hrat : log 2/(δ*T n)*L n=(log 2/δ)*W n := by dsimp [W];field_simp
  rw [hrat]
  have H' : 4*ε+log 2/δ=b := by dsimp [ε];ring
  calc _ ≤ 4*ε*W n+(log 2/δ)*W n := add_le_add_left (hreg.trans hreg') _
       _ = b*W n := by rw [←add_mul,H']

theorem original {b : ℝ} (hb : log 2<b) :
    ∀ᶠ n : ℕ in atTop,Odd n → |(S n:ℝ)/n|≤ exp (b*W n) := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ha' : 0<a := (by positivity : 0<log (2:ℝ)).trans ha
  filter_upwards [mass_upper ha,room ha' 2 (log 16) (by norm_num) (by positivity),
    room (sub_pos.mpr hab) 0 (log 2) (by norm_num) (by positivity),L_top.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with n hM hsmall hsep hl hn ho
  have hm := ThetaCompositeFactorThreshold.factor_lower (n:=n) (by omega) (P:=2) (by norm_num) ∅ (by simp)
  simp only [card_empty,pow_zero] at hm
  let M := (gcdMass n:ℝ)/n
  let C := (1-1/(n:ℝ))/2*(M-1)
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hrec := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hn'
  have hC : 0≤C := mul_nonneg (by linarith) (sub_nonneg.mpr hm)
  have hC' : C≤M := by
    have hi : 0≤1/(n:ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_right (show (1-1/(n:ℝ))/2≤1 by linarith) (sub_nonneg.mpr hm)
    change (1-1/(n:ℝ))/2*(M-1)≤1*(M-1) at h
    change (1-1/(n:ℝ))/2*(M-1)≤M;linarith only [h]
  have herror := ThetaCompositePowers.log_error (by omega) ho
  change |(S n:ℝ)/n+C|≤4*(1+L n)^2 at herror
  have hpol : 4*(1+L n)^2≤exp (a*W n) := by
    have hh := exp_le_exp.mpr hsmall
    rw [exp_add,exp_log (by norm_num),show 2*T n=T n+T n by ring,exp_add] at hh
    simp only [T,exp_log (show 0<L n by linarith)] at hh
    nlinarith only [hh,hl,mul_nonneg (by linarith : 0≤L n-1) (by linarith : 0≤3*L n+1)]
  have hpow : 2*exp (a*W n)≤exp (b*W n) := by
    rw [←exp_log (show (0:ℝ)<2 by norm_num),←exp_add,exp_le_exp];linarith only [hsep]
  have htri := abs_sub ((S n:ℝ)/n+C) C
  rw [add_sub_cancel_right,abs_of_nonneg hC] at htri
  change M≤exp (a*W n) at hM
  linarith only [htri,herror,hC',hpol,hM,hpow]

#print axioms original
end
end Arxiv.«2501.03234».ThetaCompositeExtremeUpper
