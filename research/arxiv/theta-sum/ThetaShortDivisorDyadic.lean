import ThetaShortDivisorWeights

/-! Uniformly few small divisors for integers whose logarithms are at most quadratic in the shell index. -/
namespace Arxiv.«2501.03234».ThetaShortDivisorDyadic
open Filter Real Asymptotics ThetaShortDivisorEuler ThetaShortDivisorWeights
noncomputable section

theorem absorb {σ C δ B : ℝ} (hs : 1/2<σ) (hC : 0<C) (hδ : 0<δ) :
    ∀ᶠ k : ℕ in atTop, C*(((k:ℝ)+1)^2)^(1-σ)*(1+log (((k:ℝ)+1)^2)+B/log 2)
      ≤δ*((k:ℝ)*log 2) := by
  let γ := 2*σ-1
  have hγ : 0<γ := by dsimp [γ];linarith
  have hn : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have h₂ : 0<log 2 := log_pos (by norm_num)
  have H := (isLittleO_log_rpow_atTop hγ).bound (show 0<δ*log 2/(6*C) by positivity)
  filter_upwards [hn.eventually H,(tendsto_log_atTop.comp hn).eventually_ge_atTop (1+B/log 2),
    eventually_ge_atTop (1:ℕ)] with k h hl hk
  let x := (k:ℝ)+1
  have hx : 0<x := by dsimp [x];positivity
  have hx' : 1≤x := by dsimp [x];linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hb : x≤2*(k:ℝ) := by
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    dsimp [x];linarith
  change ‖log x‖≤δ*log 2/(6*C)*‖x^γ‖ at h
  rw [Real.norm_of_nonneg (log_nonneg hx'),Real.norm_of_nonneg (rpow_nonneg hx.le _)] at h
  change 1+B/log 2≤log x at hl
  change C*(x^2)^(1-σ)*(1+log (x^2)+B/log 2)≤_
  have he : (x^2)^(1-σ)*x^γ=x := by
    rw [←rpow_natCast x 2,←rpow_mul hx.le,←rpow_add hx,Nat.cast_ofNat,show (2:ℝ)*(1-σ)+γ=1 by dsimp [γ];ring,rpow_one]
  calc
    _ ≤ C*(x^2)^(1-σ)*(3*log x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [log_pow];push_cast;linarith
    _ ≤ C*(x^2)^(1-σ)*(3*(δ*log 2/(6*C)*x^γ)) := by gcongr
    _ = δ*log 2*((x^2)^(1-σ)*x^γ)/2 := by field_simp;ring
    _ = δ*log 2*x/2 := by rw [he]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hδ.le h₂.le)]

theorem uniform {σ δ B : ℝ} (hσ : 1/2<σ) (ht : σ≤1) (hδ : 0<δ) :
    ∀ᶠ k : ℕ in atTop,∀ n : ℕ,0<n → log (n:ℝ)≤B*((k:ℝ)+1)^2 →
      ((divisorsTo n (2^k)).card:ℝ)≤((2:ℝ)^k)^(σ+δ) := by
  have hs : 0<σ := by linarith
  let C := 1/(1-(2:ℝ)^(-σ))
  have hC : 0<C := by
    have hh : (2:ℝ)^(-σ)<(2:ℝ)^((0:ℝ)) := rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simp only [rpow_zero] at hh
    dsimp [C];positivity
  filter_upwards [absorb (σ:=σ) (B:=B) hσ hC hδ] with k hk
  intro n hn hlog
  have hh := scaled (Y:=(k+1)^2) hn (by positivity) hs ht (B:=B) (by simpa only
    [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hlog)
  have hp := euler hn hs
  have H := rankin (n:=n) (R:=2^k) (by positivity) hs
  simp only [Nat.cast_pow,Nat.cast_ofNat] at H
  apply H.trans
  rw [rpow_add (by positivity : 0<(2:ℝ)^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hp.trans
  change exp (C*_)≤_
  rw [rpow_def_of_pos (by positivity),log_pow]
  apply exp_le_exp.mpr
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hh
  have hg := mul_le_mul_of_nonneg_left hh hC.le
  nlinarith only [hg,hk]

#print axioms uniform
end
end Arxiv.«2501.03234».ThetaShortDivisorDyadic
