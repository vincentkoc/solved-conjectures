import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A prime-support cutoff of exponential square-root logarithmic size. -/
namespace Arxiv.«2501.03234».ThetaPrimeSupportScale
open Filter Real
open scoped Topology
noncomputable section

def scale (p : ℕ) := √(log p)/2048
def capacity (p : ℕ) := exp (scale p)
def cutoff (p : ℕ) := ⌈exp (2*scale p)⌉₊

theorem bounds : ∀ᶠ p : ℕ in atTop,0<cutoff p ∧ 1≤log (cutoff p:ℝ) ∧
    capacity p*log (p:ℝ)≤(cutoff p:ℝ) ∧
    476*(log (cutoff p:ℝ))^2≤log (p:ℝ)/512 := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_ge_atTop (2048*30000000),eventually_ge_atTop (1:ℕ)] with p h hp
  change 2048*30000000≤√(log (p:ℝ)) at h
  let a := scale p
  have ha : 30000000≤a := by dsimp [a,scale];linarith
  have h₀ : 0≤a := by linarith
  have hL : log (p:ℝ)=(2048*a)^2 := by
    dsimp [a,scale]
    rw [show 2048*(√(log (p:ℝ))/2048)=√(log (p:ℝ)) by ring,Real.sq_sqrt (log_nonneg (by exact_mod_cast hp))]
  have hexp : log (p:ℝ)≤ exp a := by
    have h3 := pow_div_factorial_le_exp a h₀ 3
    norm_num at h3
    rw [hL]
    nlinarith only [h3,mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have he : exp (2*a)≤(cutoff p:ℝ) := Nat.le_ceil _
  have hy : 0<(cutoff p:ℝ) := (exp_pos _).trans_le he
  have hlo : 2*a≤log (cutoff p:ℝ) := by simpa using log_le_log (exp_pos _) he
  have hup : log (cutoff p:ℝ)≤3*a := by
    have hceil := Nat.ceil_lt_add_one (show 0≤exp (2*a) from (exp_pos _).le)
    have he₁ : 1≤exp (2*a) := one_le_exp (by linarith)
    have he₂ : 2≤exp a := by linarith only [add_one_le_exp a,ha]
    have hmul := mul_le_mul_of_nonneg_left he₂ (exp_pos (2*a)).le
    have hY : (cutoff p:ℝ)≤exp (3*a) := by
      rw [show 3*a=2*a+a by ring,exp_add]
      change (cutoff p:ℝ)<exp (2*a)+1 at hceil
      linarith
    simpa using log_le_log hy hY
  refine ⟨by exact_mod_cast hy,by linarith,?_,?_⟩
  · change exp a*log (p:ℝ)≤(cutoff p:ℝ)
    calc _ ≤ exp a*exp a := mul_le_mul_of_nonneg_left hexp (exp_pos _).le
         _ = exp (2*a) := by rw [←exp_add];ring_nf
         _ ≤ _ := he
  · rw [hL]
    nlinarith only [pow_le_pow_left₀ (by linarith : 0≤log (cutoff p:ℝ)) hup 2,sq_nonneg a]

#print axioms bounds
end
end Arxiv.«2501.03234».ThetaPrimeSupportScale
