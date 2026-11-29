import CunninghamProductEvenRemainder

/-! Uniform even moments for a sum of independent bounded centered steps. -/
namespace CunninghamChain.OrbitConcentration
open Finset Real OrbitMoments
open scoped Classical
noncomputable section

private theorem scale_moment {A : Type*} [Fintype A] (w Z : A→ℝ) (a : ℝ) (k : ℕ) :
    moment w (fun u => Z u/a) k=moment w Z k/a^k := by
  simp only [moment,div_pow,←mul_div_assoc,sum_div]

theorem bounded_even_moment {Q : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)]
    (w Z : (q : Q)→A q→ℝ) (wp : ∀ q a,0≤w q a) (one : ∀ q,∑ a,w q a=1)
    (center : ∀ q,∑ a,w q a*Z q a=0) (bound : ∀ q a,|Z q a|≤1) (K : ℕ)
    {L : ℝ} (lp : 1≤L) (var : ∑ q,moment (w q) (Z q) 2≤L) :
    moment (fun ω : (q : Q)→A q => ∏ q,w q (ω q)) (fun ω => ∑ q,Z q (ω q)) (2*K) ≤
      (2*exp 1*(2*K).factorial)*L^K := by
  let a := 2*sqrt L
  let Y := fun q u => Z q u/a
  have sn : 1≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt lp
  have ap : 0<a := by dsimp [a];linarith
  have square : a^2=4*L := by dsimp [a];rw [mul_pow,Real.sq_sqrt (by linarith)];ring
  have h := product_even_bound w Y wp one (fun q => by
    simp only [Y,←mul_div_assoc,←sum_div,center,zero_div]) (fun q u => by
      rw [show |Y q u|=|Z q u|/a by simp [Y,abs_div,abs_of_pos ap],div_le_iff₀ ap]
      dsimp [a]
      linarith [bound q u]) K
  have v : 4*∑ q,moment (w q) (Y q) 2≤1 := by
    simp only [Y,scale_moment,←sum_div,square]
    rw [mul_div_assoc',div_le_one (by positivity)]
    linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr v) (by norm_num : (0:ℝ)≤2)) (by positivity))
  simp only [Y,←sum_div,scale_moment] at h'
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (pow_pos ap _)] at h'
  apply h'.trans_eq
  have u : (1/2:ℝ)^(2*K)*a^(2*K)=L^K := by
    rw [←mul_pow,show (1/2:ℝ)*a=sqrt L by dsimp [a];ring,pow_mul,Real.sq_sqrt (by linarith)]
  linear_combination (2*exp 1*(2*K).factorial)*u

#print axioms bounded_even_moment
end
end CunninghamChain.OrbitConcentration
