import ThetaHorizontalShellSignal
import ThetaHorizontalShellDecay

/-! Two elementary size margins for the actual horizontal witness at a prime. -/
namespace Arxiv.«2501.03234».ThetaHorizontalSignalMargins
open Finset Filter Real Asymptotics ThetaHorizontalShellSignal ThetaHorizontalShellDecay ThetaHorizontalWitness
open ThetaReciprocalResonance
noncomputable section

theorem multiplier : ∀ᶠ p : ℕ in atTop,∀ N : ℕ,window p N (1/8) → ∀ j : ℕ,
    (j:ℝ)≤2199023255552*(N:ℝ)*(log N)^2 → j<p := by
  have H := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/8)).natCast_atTop).bound
    (by norm_num : (0:ℝ)<1/(2*2199023255552))
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with p h hp
  intro N hw j hj
  have hP : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hN : (0:ℝ)<N := (exp_pos _).trans_le hw.1
  have hP₁ : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (Nat.cast_pos.mp hN)
  change ‖(log (p:ℝ))^(2:ℝ)‖≤(1/(2*2199023255552))*‖(p:ℝ)^(1/8:ℝ)‖ at h
  rw [show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (rpow_nonneg hP.le _)] at h
  have hh : (log (N:ℝ))^2≤(log (p:ℝ))^2 :=
    pow_le_pow_left₀ (log_nonneg hN₁) (log_le_log hN (by exact_mod_cast hw.2.2.le)) _
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hw.2.1 (by norm_num : (0:ℝ)≤2199023255552))
    (hh.trans h) (sq_nonneg _) (by positivity)
  have he : 2199023255552*(p:ℝ)^(3/4+1/8:ℝ)*(1/(2*2199023255552)*(p:ℝ)^(1/8:ℝ))=p/2 := by
    calc
      _ = ((p:ℝ)^(3/4+1/8:ℝ)*(p:ℝ)^(1/8:ℝ))/2 := by ring
      _ = _ := by rw [←rpow_add hP];norm_num
  have hh' : (j:ℝ)<(p:ℝ) := (hj.trans (hu.trans_eq he)).trans_lt (by linarith only [hP])
  exact_mod_cast hh'

theorem margin {β : ℝ} (hβ : β<1) : ∀ᶠ k : ℕ in atTop,∀ N : ℕ,N∈Icc (2^k) (2^(k+1)) →
    6*((2:ℝ)^(k+1))^β≤(N:ℝ)/(268435456*log N*log (log N)) := by
  have A := absorb (K:=12*268435456) (δ:=1-β) (by norm_num) (by linarith) 2
  filter_upwards [A,eventually_ge_atTop (4:ℕ)] with k ha hk
  intro N hN
  let X := (2:ℝ)^k
  have hx : 0<X := by dsimp [X];positivity
  have hl : X≤N := by dsimp only [X];exact_mod_cast (mem_Icc.mp hN).1
  have hu : (N:ℝ)≤(2:ℝ)^(k+1) := by exact_mod_cast (mem_Icc.mp hN).2
  have hn : (0:ℝ)<N := hx.trans_le hl
  have hlog : 1<log (N:ℝ) := by
    have h := log_le_log hx hl
    dsimp only [X] at h
    rw [log_pow] at h
    have hk' : (4:ℝ)≤k := by exact_mod_cast hk
    nlinarith only [h,mul_le_mul_of_nonneg_right hk' (show (0:ℝ)≤log 2 by positivity),log_two_gt_d9]
  have hlog' : log (N:ℝ)≤(k:ℝ)+1 := by
    have h := log_le_log hn hu
    rw [log_pow,Nat.cast_add,Nat.cast_one] at h
    have h' := mul_le_mul_of_nonneg_left (show log 2≤1 by linarith only [log_two_lt_d9])
      (show (0:ℝ)≤k+1 by positivity)
    linarith only [h,h']
  have hlog₂ := (log_le_self (show 0≤log (N:ℝ) by linarith)).trans hlog'
  have hlog₂pos : 0<log (log (N:ℝ)) := log_pos hlog
  have hd : 268435456*log (N:ℝ)*log (log (N:ℝ))≤268435456*((k:ℝ)+1)^2 := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hlog' (by norm_num : (0:ℝ)≤268435456))
      hlog₂ hlog₂pos.le (by positivity)).trans_eq
    ring
  have htwo : (2:ℝ)^β≤2 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hβ.le
  rw [pow_succ,mul_rpow hx.le (by norm_num)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (6*(X^β*2))*(268435456*((k:ℝ)+1)^2) := by gcongr
    _ = X^β*(12*268435456*((k:ℝ)+1)^2) := by ring
    _ ≤ X^β*X^(1-β) := mul_le_mul_of_nonneg_left ha (rpow_nonneg hx.le _)
    _ = X := by rw [←rpow_add hx,show β+(1-β)=1 by ring,rpow_one]
    _ ≤ _ := hl

#print axioms multiplier
#print axioms margin
end
end Arxiv.«2501.03234».ThetaHorizontalSignalMargins
