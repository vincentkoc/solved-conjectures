import Erdos722SeparatedRefinementFamilies

/-! # A uniform packing rate above a moving support density -/
namespace Erdos722.BlockRefinements.Model
open Finset Real
noncomputable section

/-- The loss estimate remains quantitative when the target separation and the density both tend to zero. -/
theorem relative_rate {ρ x : ℝ} (hr : 0≤ρ) (hx : 0≤x) (small : x≤1) :
    ρ*x^2/2 ≤ log (1+x)*((1+2*x)*ρ)-log (1+(exp (log (1+x))-1)*ρ) := by
  have one : 0<1+x := by linarith
  rw [exp_log one]
  have arg : 0<1+(1+x-1)*ρ := by rw [add_sub_cancel_left];positivity
  have lower := log_le_sub_one_of_pos (inv_pos.mpr one)
  rw [log_inv] at lower
  have key : x/(1+x)≤log (1+x) := by
    have eq : (1+x)⁻¹-1= -(x/(1+x)) := by field_simp;ring
    linarith only [lower,eq]
  have l := mul_le_mul_of_nonneg_right key (by positivity : 0≤(1+2*x)*ρ)
  have u := log_le_sub_one_of_pos arg
  have eq : x/(1+x)*((1+2*x)*ρ)-x*ρ=ρ*x^2/(1+x) := by field_simp;ring
  have cut : ρ*x^2/2≤ρ*x^2/(1+x) :=
    div_le_div_of_nonneg_left (by positivity) one (by linarith)
  linarith only [l,u,eq,cut]

theorem moving_family {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)
    {x : ℝ} (hx : 0≤x) (small : x≤1) (possible : (1+2*x)*M.fraction≤1)
    (pattern : 0<M.pattern.card) (km : k≤m) :
    ∃ F,M.Separated ((1+2*x)*M.fraction) F ∧
      exp (M.fraction*x^2/2*M.master.card)≤(F.card:ℝ)*(Fintype.card V).factorial := by
  obtain ⟨F,sep,size⟩ := M.finite_family (s:=log (1+x)) (log_nonneg (by linarith))
    possible pattern km
  refine ⟨F,sep,le_trans (exp_le_exp.mpr ?_) size⟩
  exact mul_le_mul_of_nonneg_right (relative_rate (by unfold fraction;positivity) hx small) (Nat.cast_nonneg _)

#print axioms relative_rate
#print axioms moving_family
end
end Erdos722.BlockRefinements.Model
