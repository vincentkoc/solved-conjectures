import Erdos478LogarithmicInversion

/-! The cost of passing between consecutive quadratic gap counts is sublinear in that count. -/
namespace Erdos478.ReflectedOrbit
open Real Filter
noncomputable section

theorem successor_mass (c δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)+1)*(n+2)*(log (((n:ℝ)+1)*(n+2))+c) ≤
      (n:ℝ)*(n+1)*(log ((n:ℝ)*(n+1))+c+δ) := by
  have tail := log_affine_sublinear 4 (4*log 3+2*c+2) δ (by norm_num) hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually tail,eventually_ge_atTop 1] with n err hn
  let x : ℝ := n
  have hx : 1≤x := by dsimp [x]; exact_mod_cast hn
  have xp : 0<x := by linarith
  have h1 : 0<x+1 := by linarith
  have h2 : 0<x+2 := by linarith
  have l := log_le_sub_one_of_pos (div_pos h2 xp)
  rw [log_div h2.ne' xp.ne'] at l
  have slope := mul_le_mul_of_nonneg_left l xp.le
  have cancel : x*((x+2)/x-1)=2 := by field_simp; ring
  rw [cancel] at slope
  have u := log_le_log h2 (show x+2≤3*x by linarith)
  rw [log_mul (by norm_num) xp.ne'] at u
  have v := log_le_log h1 (show x+1≤x+2 by linarith)
  have inner : (x+2)*(log ((x+1)*(x+2))+c) ≤ x*(log (x*(x+1))+c+δ) := by
    rw [log_mul h1.ne' h2.ne',log_mul xp.ne' h1.ne']
    change 4*log x+(4*log 3+2*c+2)≤δ*x at err
    nlinarith only [slope,err,u,v]
  nlinarith only [mul_le_mul_of_nonneg_left inner h1.le]

#print axioms successor_mass
end
end Erdos478.ReflectedOrbit