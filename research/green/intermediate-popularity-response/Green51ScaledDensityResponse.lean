import Green51FullDimensionResponse

/-! # The upper envelope at an arbitrary square-root density loss -/

open scoped Pointwise

open Finset Filter Real Green50Downsets Green53ParityThreshold
open scoped Classical Topology
namespace Green51DensityResponse

theorem normalized_upper {n : ℕ} (big : 64 ≤ n) {ε : ℝ}
    (enough : (data n:ℝ)*Green51HammingCapacity.central (data n) ≤ ε*(2:ℝ)^Green51MixedHamming.address_width n) :
    normalized n ε ≤ (max 0 (1-ε/Green51HammingCapacity.central (data n))+1/(n:ℝ))/((data n:ℝ)/n) := by
  have fit := Green51MixedHamming.width_fit big
  have dp : (0:ℝ) < data n := by exact_mod_cast (show 0 < data n by unfold data;omega)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (div_pos dp np)).2
  have upper := response_upper big enough
  have red := rounding (by omega : 0 < n)
  apply le_trans _ (upper.trans (add_le_add le_rfl red))
  apply le_of_eq
  unfold normalized
  field_simp <;> ring

theorem scaled_upper {ε : ℕ→ℝ} {c B : ℝ} (pos : 0 < c)
    (loss : Tendsto (fun n : ℕ => sqrt (n:ℝ)*ε n) atTop (𝓝 c))
    (above : max 0 (1-sqrt (2*π)*c) < B) : ∀ᶠ n : ℕ in atTop, normalized n (ε n) < B := by
  have ratio := central_ratio loss
  have small : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := (((tendsto_const_nhds (x:=(0:ℝ))).max ((tendsto_const_nhds (x:=(1:ℝ))).sub ratio)).add small).div
    data_fraction (by norm_num : (1:ℝ)≠0)
  have edge : (max 0 (1-c/(1/sqrt (2*π)))+0)/1 < B := by
    simpa only [add_zero,div_one,div_div_eq_mul_div, mul_comm c] using above
  filter_upwards [lim.eventually_lt_const edge,upper_for_scaled_loss pos loss,eventually_ge_atTop 64] with n lt h big
  exact (normalized_upper big h).trans_lt lt

end Green51DensityResponse

#print axioms Green51DensityResponse.normalized_upper
#print axioms Green51DensityResponse.scaled_upper
