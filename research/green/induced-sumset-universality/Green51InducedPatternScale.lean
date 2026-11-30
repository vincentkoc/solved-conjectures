import Green51SizedWalshMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Geometric candidate sizes at a logarithmic vertex budget -/

open scoped Pointwise

open Real Filter Topology
namespace Green51InducedSumsetUniversality
open scoped Classical

theorem pow_as_exp {x : ℝ} (pos : 0<x) (n : ℕ) : x^n=exp (log x*n) := by
  rw [mul_comm,←log_pow,exp_log (pow_pos pos n)]

theorem square_exp (x : ℝ) : (exp x)^2=exp (2*x) := by
  rw [sq,←exp_add];congr 1;ring

theorem exp_along {b : ℝ} (pos : 0<b) : Tendsto (fun n : ℕ => exp (b*n)) atTop atTop :=
  tendsto_exp_atTop.comp (Tendsto.const_mul_atTop pos tendsto_natCast_atTop_atTop)

theorem linear_ratio {b : ℝ} (pos : 0<b) :
    Tendsto (fun n : ℕ => (n:ℝ)/exp (b*n)) atTop (𝓝 0) := by
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) b pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [Function.comp_def,div_eq_mul_inv,←exp_neg,neg_mul] using lim

theorem fractional_power {β θ : ℝ} (bp : 0<β) (bu : β≤1) {m n : ℕ} (size : (m:ℝ)≤θ*n) :
    exp ((θ*log β)*n)≤β^m := by
  rw [pow_as_exp bp]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left size (log_nonpos bp.le bu)
  linarith only [h]

theorem geometric_parameters {β γ η θ a : ℝ} (bp : 0<β) (bu : β≤1) (bg : β<γ) (hp : 0<η)
    (tp : 0≤θ) (ap : 0<a) (small : a<log 2/4) (gap : 0<a+θ*log β) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,(m:ℝ)≤θ*n →
      1≤exp (-a*n)*(2:ℝ)^n ∧
      1≤(γ-β)*((2:ℝ)^n*β^m) ∧
      (m:ℝ)*(2*exp (-a*n))^2<η^2*(β^m)^2 := by
  let q := θ*log β
  have L : 0<log 2 := log_pos (by norm_num)
  have g1 := exp_along (show 0<log 2-a by linarith)
  have g2 := exp_along (show 0<log 2+q by dsimp [q];linarith)
  have z : 0<2*(a+q) := by dsimp [q];linarith only [gap]
  have ratio := (linear_ratio z).const_mul (4*θ)
  rw [mul_zero] at ratio
  have last := ratio.eventually (gt_mem_nhds (sq_pos_of_pos hp))
  filter_upwards [(tendsto_atTop.mp g1) 1,(tendsto_atTop.mp g2) (1/(γ-β)),last] with n h1 h2 h3
  intro m bound
  let x := (n:ℝ)
  have floor := fractional_power bp bu bound
  change exp (q*x)≤β^m at floor
  change 1≤exp ((log 2-a)*x) at h1
  change 1/(γ-β)≤exp ((log 2+q)*x) at h2
  change 4*θ*(x/exp (2*(a+q)*x))<η^2 at h3
  have norm1 : exp (-a*x)*(2:ℝ)^n=exp ((log 2-a)*x) := by rw [pow_as_exp (by norm_num : (0:ℝ)<2),←exp_add];congr 1;dsimp [x];ring
  have norm2 : (2:ℝ)^n*exp (q*x)=exp ((log 2+q)*x) := by rw [pow_as_exp (by norm_num : (0:ℝ)<2),←exp_add];congr 1;dsimp [x];ring
  change 1≤exp (-a*x)*(2:ℝ)^n ∧ _
  refine ⟨norm1.symm ▸ h1,?_,?_⟩
  · have low := (div_le_iff₀ (sub_pos.mpr bg)).mp h2
    rw [←norm2,mul_comm _ (γ-β)] at low
    exact low.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor (by positivity)) (sub_nonneg.mpr bg.le))
  · have rel : (exp (q*x))^2/(exp (-a*x))^2=exp (2*(a+q)*x) := by
      rw [square_exp,square_exp,←exp_sub];congr 1;ring
    rw [←mul_div_assoc,div_lt_iff₀ (exp_pos _),←rel,←mul_div_assoc,lt_div_iff₀ (sq_pos_of_pos (exp_pos _))] at h3
    calc (m:ℝ)*(2*exp (-a*x))^2 ≤ (θ*x)*(2*exp (-a*x))^2 := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
         _ = 4*θ*x*(exp (-a*x))^2 := by ring
         _ < _ := h3
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le floor 2) (sq_nonneg _)

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.pow_as_exp
#print axioms Green51InducedSumsetUniversality.square_exp
#print axioms Green51InducedSumsetUniversality.exp_along
#print axioms Green51InducedSumsetUniversality.linear_ratio
#print axioms Green51InducedSumsetUniversality.fractional_power
#print axioms Green51InducedSumsetUniversality.geometric_parameters
