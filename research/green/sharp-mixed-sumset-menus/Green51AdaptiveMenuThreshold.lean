import Green51ForcedHistogramLoss
import Green51TemplateMenuEntropy
import Green51SubspaceMenuDensityLoss

/-! # Sharpness at every positive exponential rate for mixed-sumset menus -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green53MedianAffineBlocking Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical Pointwise

theorem linear_template {h r : ℕ} {A : Finset (space_group h r)} (mem : A∈menu h r) :
    ∃ U : Submodule (ZMod 2) (space_group h r),(A : Set (space_group h r))=U := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp mem
  refine ⟨(forms f).ker.prod (⊥ : Submodule (ZMod 2) (Cube r)),?_⟩
  ext ⟨x,y⟩
  simp [template,quotient_fibre,LinearMap.mem_ker,eq_comm]

theorem anchor_positive (h : ℕ) : 0<anchor_threshold h := by
  have sh := share_positive h
  unfold anchor_threshold height
  positivity

theorem summand_grows (h : ℕ) : Tendsto (fun r => 2^(marked h r):ℕ→ℕ) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℕ) by decide)).comp (marked_grows h)

/-- For every positive entropy budget, fixed binary subspace menus force a total variation
gap on every sample and a sumset density gap with probability tending to one. -/
theorem original {η : ℝ} (ep : 0<η) :
    ∃ h : ℕ,0<h ∧ Tendsto (budget h) atTop atTop ∧ Tendsto (fun r => 2^(marked h r):ℕ→ℕ) atTop atTop ∧
      (∀ᶠ r in atTop,log (((menu h r).card:ℝ)+1)<η*budget h r) ∧
      (∀ r,∀ A∈menu h r,A.card=2^(marked h r) ∧ A.card*budget h r=Fintype.card (space_group h r) ∧
        ∃ U : Submodule (ZMod 2) (space_group h r),(A : Set (space_group h r))=U) ∧
      0<anchor_threshold h ∧ (∀ r,∀ B : Finset (space_group h r),B.card=budget h r →
        ∃ A∈menu h r,anchor_threshold h≤ mixed_distance B A 1) ∧ 0< share h/8 ∧
      Tendsto (fun r => ((too_large (menu h r) (budget h r) (1-exp (-1)-share h/8)).card:ℝ)/
        ((Fintype.card (space_group h r)).choose (budget h r):ℝ)) atTop (𝓝 0) := by
  obtain ⟨h,hp,rate⟩ := choose_budget ep
  refine ⟨h,hp,budget_grows h,summand_grows h,rate,?_,anchor_positive h,squeezed_histogram h,
    div_pos (share_positive h) (by norm_num),smaller_sumset h hp⟩
  intro r A mem
  rw [template_shape mem,parent_card]
  exact ⟨rfl,rfl,linear_template mem⟩

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.linear_template
#print axioms Green51SharpMixedMenus.anchor_positive
#print axioms Green51SharpMixedMenus.summand_grows
#print axioms Green51SharpMixedMenus.original
