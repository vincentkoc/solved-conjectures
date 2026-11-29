import Green51UniformHyperplaneWindow
import Green51ManyQuarterSizeRoots

/-! # Single missing directions and the count of codimension-two binary sumsets at the critical window -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Green51BoundaryPairs Green51ProfileLaws Filter Finset Module
open scoped Topology

theorem unique_critical (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => ((uniqueRows (Half n) (k n)).card:ℝ)/((volume n).choose (k n):ℝ))
      atTop (𝓝 (Real.exp (-t)*Real.exp (-Real.exp (-t)))) := by
  have h := fixed_point_mass k center 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,div_one] at h
  exact h.congr fun n => by rw [unique_layer]; rfl

theorem conditional_unique_critical (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => ((uniqueRows (Half n) (k n)).card:ℝ)/(selected (Half n) {k n}).card)
      atTop (𝓝 (Real.exp (-t)*Real.exp (-Real.exp (-t))/(1-Real.exp (-Real.exp (-t))))) := by
  have pos : 0<1-Real.exp (-Real.exp (-t)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))
  have law := (unique_critical k center).div (fixed_hyperplane_window k center) pos.ne'
  apply law.congr'
  filter_upwards [critical_size_valid k center] with n good
  exact div_div_div_cancel_right₀ (by exact_mod_cast (Nat.choose_pos good.2).ne') _ _

theorem critical_affine_roots (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t))
    {a : ℝ} (below : a<Real.exp (-t)*Real.exp (-Real.exp (-t))) : ∀ᶠ n in atTop,
    a*((volume n).choose (k n):ℝ) < (dimensionFamily (Half n) (k n) (n+1)).card := by
  filter_upwards [critical_size_valid k center,(unique_critical k center).eventually_const_lt below,
    volume_grows.eventually_gt_atTop 2] with n good close large
  have pos : 0<((volume n).choose (k n):ℝ) := by exact_mod_cast Nat.choose_pos good.2
  have dim : finrank (ZMod 2) (Half n)=(n+1)+2 := by simp [Half]
  exact ((lt_div_iff₀ pos).mp close).trans_le (Nat.cast_le.mpr (unique_to_dimension (n+1) (k n) dim large good.1))

end Green51PoissonRows

#print axioms Green51PoissonRows.unique_critical
#print axioms Green51PoissonRows.conditional_unique_critical
#print axioms Green51PoissonRows.critical_affine_roots
