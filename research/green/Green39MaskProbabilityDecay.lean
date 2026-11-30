import Mathlib

/-! # Polynomial costs of masks and directions versus sparse-window failure -/

open Real Filter

namespace Green39MaskProbabilityDecay

theorem gain {a h : ℝ} (ap : 0 < a) (hp : 0 ≤ h) (large : 15360/a^3 ≤ h) :
    40*h^2 ≤ exp (a*h/4) := by
  have lo := (div_le_iff₀ (pow_pos ap 3)).mp large
  have times := mul_le_mul_of_nonneg_right lo (sq_nonneg h)
  have upper := pow_div_factorial_le_exp (a*h/4) (show 0 ≤ a*h/4 by positivity) 3
  norm_num [Nat.factorial] at upper
  linarith only [times,upper]

theorem accumulation {a h η x N : ℝ} (hp : 0 < h) (en : 0 ≤ η)
    (windows : x ≤ 4*N*h) (average : exp (a*h/4)=x*η) (gain : 40*h^2 ≤ exp (a*h/4)) :
    10*h ≤ N*η := by
  have step := mul_le_mul_of_nonneg_right windows en
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [step,average,gain]

theorem mask_cost (N : ℕ) {h : ℝ} (length : (N:ℝ) ≤ 3*h) :
    (2:ℝ)^N ≤ exp (3*h) := by
  have two : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have le := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two N
  rw [←exp_nat_mul,mul_one] at le
  exact le.trans (exp_le_exp.mpr length)

theorem parameters {p k : ℕ} (hk : 6 ≤ k) (sq : p < (k+1)^2) :
    (p:ℝ)*((p:ℝ)+1) ≤ (k:ℝ)^5 := by
  have big : (6:ℝ) ≤ k := by exact_mod_cast hk
  have bound : (p:ℝ) < ((k:ℝ)+1)^2 := by exact_mod_cast sq
  have lo : (p:ℝ) ≤ 2*(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-3)]
  have hi : (p:ℝ)+1 ≤ 3*(k:ℝ)^2 := by nlinarith
  have le := mul_le_mul lo hi (by positivity) (by positivity)
  have cap := mul_le_mul_of_nonneg_right big (show 0 ≤ (k:ℝ)^4 by positivity)
  linarith only [le,cap]

theorem decay (p k N : ℕ) {h x : ℝ} (hk : 6 ≤ k) (sq : p < (k+1)^2) (scale : exp h=k)
    (hn : 0 ≤ h) (size : (N:ℝ) ≤ 3*h) (many : 10*h ≤ x) :
    (p:ℝ)*2^N*((p:ℝ)+1)*exp (-x) ≤ exp (-h) := by
  have e : (k:ℝ)^5=exp (5*h) := by rw [←scale,show (5:ℝ)=(5:ℕ) by norm_num,exp_nat_mul]
  calc
    _ = ((p:ℝ)*((p:ℝ)+1))*2^N*exp (-x) := by ring
    _ ≤ (k:ℝ)^5*exp (3*h)*exp (-x) := by gcongr;exact parameters hk sq;exact mask_cost N size
    _ = exp (5*h+3*h+-x) := by rw [e,exp_add,exp_add]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

#print axioms gain
#print axioms accumulation
#print axioms mask_cost
#print axioms parameters
#print axioms decay

end Green39MaskProbabilityDecay
