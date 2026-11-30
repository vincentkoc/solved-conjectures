import Green51GaussianDensityObstruction
import Green51LogarithmicDensityBudget

/-! # A logarithmic density factor in Green's guaranteed coset codimension -/

open scoped Pointwise

open Filter Topology
namespace Green51DensityRadiusBound
open scoped Classical

theorem small_density_codimension {α : ℝ} (ha : 0<α) (small : α≤density_base^2) :
    ∀ᶠ n : ℕ in atTop,Real.log (1/α)/(4*(-Real.log density_base))*Real.sqrt n ≤
      ((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  obtain ⟨K,hk,prob,budget⟩ := logarithmic_budget base_pos base_lt_one ha small
  have tail := prob.trans_lt (pow_lt_pow_left₀ base_lt_tail base_pos.le hk.ne')
  have eventually := density_obstruction hk (z:=1) (ε:=1/2) zero_lt_one tail (by norm_num) (by norm_num)
  filter_upwards [eventually] with n bound
  calc
    Real.log (1/α)/(4*(-Real.log density_base))*Real.sqrt n =
        ((Real.log (1/α)/(2*(-Real.log density_base)))/2)*Real.sqrt n := by ring
    _ ≤ ((K:ℝ)/2)*Real.sqrt n := by gcongr
    _ = (1-1/2:ℝ)*K*1*Real.sqrt n := by ring
    _ ≤ _ := bound

theorem explicit_density_bound : ∃ c α₀ : ℝ,0<c ∧ 0<α₀ ∧ ∀ α : ℝ,0<α → α≤α₀ →
    ∀ᶠ n : ℕ in atTop,c*Real.log (1/α)*Real.sqrt n ≤ ((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  have pos : 0 < -Real.log density_base := neg_pos.mpr (Real.log_neg base_pos base_lt_one)
  refine ⟨1/(4*(-Real.log density_base)),density_base^2,by positivity,pow_pos base_pos 2,?_⟩
  intro α ha small
  convert small_density_codimension ha small using 5 <;> ring

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.small_density_codimension
#print axioms Green51DensityRadiusBound.explicit_density_bound
