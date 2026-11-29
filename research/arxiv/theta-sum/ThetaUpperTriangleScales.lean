import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Explicit logarithmic choices in the upper-triangle estimate. -/
namespace Arxiv.«2501.03234».ThetaUpperTriangleScales
open Filter Real
noncomputable section

def L (p : ℕ) := 1+log (p:ℝ)
def radius (p : ℕ) := ⌈(L p)^2⌉₊
def budget (p : ℕ) := ⌈4+16*(radius p:ℝ)^2*log (p:ℝ)⌉₊

theorem choices : ∀ᶠ p : ℕ in atTop,
    0<radius p ∧ radius p≤p/2 ∧ 0<budget p ∧ 1≤log (budget p:ℝ) ∧
    16*(radius p:ℝ)^2*log (p:ℝ)≤(budget p:ℝ) ∧
    2*(2+32*log (budget p:ℝ)+8*(1+log (p:ℝ))^2/radius p)≤512*(1+log (L p)) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 100,eventually_ge_atTop (1:ℕ)] with p h hp
  change 100≤log (p:ℝ) at h
  let l := log (p:ℝ)
  let x := L p
  have hL : 100≤l := h
  have hx : 1≤x := by dsimp [x,L];linarith only [h]
  have hx₁ : 0<x := by linarith
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hR₁ : x^2≤(radius p:ℝ) := Nat.le_ceil _
  have hR₂ : (radius p:ℝ)<x^2+1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have hR₀ : 0<(radius p:ℝ) := (pow_pos hx₁ 2).trans_le hR₁
  have hRp : radius p≤p/2 := by
    have hex := pow_div_factorial_le_exp l (by linarith : 0≤l) 3
    norm_num at hex
    rw [show exp l=(p:ℝ) from exp_log hp'] at hex
    have hx' : x=1+l := rfl
    have hz : (2:ℝ)*radius p≤p := by
      rw [hx'] at hR₂
      nlinarith only [hR₂,hL,hex,mul_le_mul_of_nonneg_right hL (sq_nonneg l),sq_nonneg (l-2)]
    have hnat : 2*radius p≤p := by exact_mod_cast hz
    omega
  have hY₀ : 4+16*(radius p:ℝ)^2*l≤(budget p:ℝ) := Nat.le_ceil _
  have hM : 0≤16*(radius p:ℝ)^2*l := by positivity [show 0≤l by linarith]
  have hY : 0<(budget p:ℝ) := by linarith
  have hY₁ : 1≤log (budget p:ℝ) := by
    have he := log_le_log (show (0:ℝ)<2^2 by norm_num) (show (2:ℝ)^2≤(budget p:ℝ) by nlinarith only [hM,hY₀])
    rw [log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith only [he,log_two_gt_d9]
  have hR : (radius p:ℝ)≤2*x^2 := by nlinarith only [hR₂,one_le_pow₀ hx (n:=2)]
  have hsmall : (budget p:ℝ)≤69*x^5 := by
    have hlt : (budget p:ℝ)<(4+16*(radius p:ℝ)^2*l)+1 := Nat.ceil_lt_add_one (by linarith)
    have hsq := pow_le_pow_left₀ hR₀.le hR 2
    have hh := mul_le_mul hsq (show l≤x by dsimp [x,l,L];linarith)
      (by linarith : 0≤l) (sq_nonneg _)
    nlinarith only [hlt,hh,one_le_pow₀ hx (n:=5)]
  have hylog := log_le_log hY hsmall
  rw [log_mul (by norm_num) (pow_pos hx₁ _).ne',log_pow] at hylog
  have h69 : log 69≤7 := by
    have hb := log_le_log (by norm_num : (0:ℝ)<69) (by norm_num : (69:ℝ)≤2^7)
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith only [hb,log_two_lt_d9]
  have hdiv : 8*x^2/(radius p:ℝ)≤8 := (div_le_iff₀ hR₀).mpr (by linarith only [hR₁])
  refine ⟨by exact_mod_cast hR₀,hRp,by exact_mod_cast hY,hY₁,by linarith only [hY₀],?_⟩
  change 2*(2+32*log (budget p:ℝ)+8*x^2/(radius p:ℝ))≤512*(1+log x)
  norm_num only [Nat.cast_ofNat] at hylog
  linarith only [hylog,h69,hdiv,log_nonneg hx]

#print axioms choices
end
end Arxiv.«2501.03234».ThetaUpperTriangleScales
