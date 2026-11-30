import MinModulusSamplingBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # The binomial transition scale from Wallis's product -/

open Finset Real Filter
open scoped Topology
namespace Arxiv.«2607.08366».RandomValidity

theorem twice_scale {n : ℕ} (hn : 0<n) : 2*scale n=(2*n).choose n := by
  have h := Nat.choose_mul_succ_eq (2*n-1) n
  rw [show 2*n-1+1=2*n by omega,show 2*n-n=n by omega] at h
  exact Nat.eq_of_mul_eq_mul_right hn (by unfold scale;linarith only [h])

theorem wallis_scale {n : ℕ} (hn : 0<n) :
    Wallis.W n * ((2*(scale n:ℝ))^2) * (2*n+1) = ((4:ℝ)^n)^2 := by
  have c : 2*(scale n:ℝ) = (2*n).choose n := by exact_mod_cast twice_scale hn
  have h := Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at h
  have hf : (((2*n).choose n:ℕ):ℝ)*(n.factorial:ℝ)*n.factorial=(2*n).factorial := by exact_mod_cast h
  rw [c,Wallis.W_eq_factorial_ratio,←hf]
  rw [show (2:ℝ)^(4*n)=((4:ℝ)^n)^2 by rw [pow_mul,pow_right_comm (4:ℝ) n 2];norm_num]
  have cp : (0:ℝ)<((2*n).choose n:ℕ) := by exact_mod_cast Nat.choose_pos (show n≤2*n by omega)
  field_simp

theorem scale_asymptotic :
    Tendsto (fun n : ℕ => (scale n:ℝ)*sqrt n/(4:ℝ)^n) atTop (𝓝 (1/(2*sqrt π))) := by
  have h := (Stirling.tendsto_self_div_two_mul_self_add_one.div Wallis.tendsto_W_nhds_pi_div_two
    (by positivity : π/2 ≠ 0)).sqrt
  have lim := h.div_const 2
  have c : sqrt ((1/2)/(π/2))/2 = 1/(2*sqrt π) := by
    rw [show (1/2:ℝ)/(π/2)=1/π by field_simp,Real.sqrt_div (by norm_num),Real.sqrt_one]
    ring
  rw [c] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hx := wallis_scale hn
  have wpos := Wallis.W_pos n
  have bpos : 0<(4:ℝ)^n := by positivity
  have eq : ((2*(scale n:ℝ))*sqrt n/(4:ℝ)^n)^2 = ((n:ℝ)/(2*n+1))/Wallis.W n := by
    rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    nlinarith only [hx]
  change sqrt (((n:ℝ)/(2*n+1))/Wallis.W n)/2=(scale n:ℝ)*sqrt n/4^n
  rw [←eq,sqrt_sq (by positivity)]
  ring

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.twice_scale
#print axioms Arxiv.«2607.08366».RandomValidity.wallis_scale
#print axioms Arxiv.«2607.08366».RandomValidity.scale_asymptotic
