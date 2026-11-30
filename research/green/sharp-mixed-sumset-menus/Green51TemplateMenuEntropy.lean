import Green51CompressedTemplateDensities
import Mathlib.Analysis.SpecificLimits.Normed

/-! # An arbitrarily small entropy rate for the subspace menus -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51SharpMixedMenus
open scoped Classical

noncomputable def entropy_majorant (h r : ℕ) : ℝ :=
  ((levels h:ℝ)+((levels h:ℝ)^2+1)/marked h r)*log 2/(2:ℝ)^h

theorem entropy_limit (h : ℕ) : Tendsto (entropy_majorant h) atTop (𝓝 ((levels h:ℝ)*log 2/(2:ℝ)^h)) := by
  have gm : Tendsto (fun r => (marked h r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (marked_grows h)
  have small := (tendsto_const_nhds (x:=(levels h:ℝ)^2+1)).div_atTop gm
  unfold entropy_majorant
  simpa only [add_zero] using (((tendsto_const_nhds (x:=(levels h:ℝ))).add small).mul_const (log 2)).div_const ((2:ℝ)^h)

theorem catalogue_entropy (h r : ℕ) :
    log (((menu h r).card:ℝ)+1)/budget h r≤entropy_majorant h r := by
  let m := marked h r
  let l := levels h
  have raw : (menu h r).card+1≤2^((m+l)*l+1) := by
    have count := catalogue_size m l r
    have one : 1≤2^((m+l)*l) := Nat.one_le_two_pow
    change (catalogue m l r).card+1≤_
    rw [pow_succ];omega
  have le := log_le_log (by positivity : 0<((menu h r).card:ℝ)+1)
    (show ((menu h r).card:ℝ)+1≤(2:ℝ)^((m+l)*l+1) by exact_mod_cast raw)
  rw [log_pow] at le
  have den : 0<(m:ℝ) := by exact_mod_cast marked_positive h r
  apply (div_le_div_of_nonneg_right le (by positivity : (0:ℝ)≤budget h r)).trans_eq
  change (((m+l)*l+1:ℕ):ℝ)*log 2/(2^h*m:ℕ)=((l:ℝ)+((l:ℝ)^2+1)/m)*log 2/(2:ℝ)^h
  push_cast
  field_simp
  ring

theorem vanishing_entropy : Tendsto (fun h : ℕ => (levels h:ℝ)*log 2/(2:ℝ)^h) atTop (𝓝 0) := by
  have lin := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have small := (tendsto_const_nhds (x:=(6:ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have lim := (((lin.const_mul 2).add small).mul_const (log 2))
  simp only [mul_zero,zero_add,zero_mul] at lim
  apply lim.congr
  intro h
  unfold levels
  push_cast
  ring

theorem choose_budget {η : ℝ} (ep : 0<η) :
    ∃ h : ℕ,0<h ∧ ∀ᶠ r in atTop,log (((menu h r).card:ℝ)+1)<η*budget h r := by
  obtain ⟨h,hp,small⟩ := ((eventually_gt_atTop (0:ℕ)).and (vanishing_entropy.eventually_lt_const ep)).exists
  refine ⟨h,hp,?_⟩
  filter_upwards [(entropy_limit h).eventually_lt_const small] with r hr
  have bp : 0<(budget h r:ℝ) := by rw [index_size];positivity
  exact (div_lt_iff₀ bp).mp ((catalogue_entropy h r).trans_lt hr)

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.entropy_majorant
#print axioms Green51SharpMixedMenus.entropy_limit
#print axioms Green51SharpMixedMenus.catalogue_entropy
#print axioms Green51SharpMixedMenus.vanishing_entropy
#print axioms Green51SharpMixedMenus.choose_budget
