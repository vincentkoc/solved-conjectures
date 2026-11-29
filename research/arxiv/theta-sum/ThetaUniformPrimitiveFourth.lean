import ThetaPrimitiveFirstMoment
import ThetaPrimitiveMomentBudget

/-! Every large odd conductor carries primitive fourth moment on the scale of its primitive character count. -/
namespace Arxiv.«2501.03234».ThetaUniformPrimitiveFourth
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower
noncomputable section

private theorem majorant (x : ℝ) (hx : 0≤x) : x≤1/4+64*x^4 := by
  by_cases h : x≤1/4
  · nlinarith only [h,pow_nonneg hx 4]
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) (le_of_not_ge h) 3) hx
    nlinarith only [hh]

theorem fourth : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],_root_.Odd q →
    (q.totient:ℝ)^2≤2048*q*∑ χ∈good q,‖LFunction χ 1‖^4 := by
  filter_upwards [ThetaPrimitiveMomentBudget.relative,eventually_ge_atTop (2:ℕ)] with q hr hq
  intro inst ho
  obtain ⟨h₁,h₂⟩ := hr ho
  let s := good q
  have h := ThetaPrimitiveFirstMoment.error hq
  have hrev' := norm_sub_norm_le ((s.card:ℕ):ℂ) (∑ χ∈s,LFunction χ 1)
  rw [norm_sub_rev,Complex.norm_natCast] at hrev'
  have hlin : ‖∑ χ∈s,LFunction χ 1‖≤∑ χ∈s,‖LFunction χ 1‖ := norm_sum_le ..
  have ht := sum_le_sum (fun χ (_ : χ∈s) => majorant _ (norm_nonneg (LFunction χ 1)))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at ht
  change 2*_≤(s.card:ℝ) at h₁
  change ‖(∑ χ∈s,LFunction χ 1)-(s.card:ℂ)‖≤_ at h
  have hstrong : (s.card:ℝ)≤256*∑ χ∈s,‖LFunction χ 1‖^4 := by linarith only [h,h₁,hrev',hlin,ht]
  change _≤2048*(q:ℝ)*∑ χ∈s,‖LFunction χ 1‖^4
  change _≤8*(q:ℝ)*(s.card:ℝ) at h₂
  nlinarith only [h₂,mul_le_mul_of_nonneg_left hstrong (Nat.cast_nonneg q (α:=ℝ))]

#print axioms fourth
end
end Arxiv.«2501.03234».ThetaUniformPrimitiveFourth
