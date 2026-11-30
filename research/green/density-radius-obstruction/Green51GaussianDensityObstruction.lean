import Green51GaussianRadiusExcess
import Green51CodimensionDensityTransfer

/-! # Square-root codimension of the unrestricted density extremum -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53MedianQuotientThreshold
  Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound
open scoped Classical

theorem density_obstruction {K : ℕ} (hk : 0<K) {α z ε : ℝ} (hz : 0<z)
    (hm : α<(normal_tail z)^K) (he : 0<ε) (leone : ε≤1) :
    ∀ᶠ n : ℕ in atTop,(1-ε)*(K:ℝ)*z*Real.sqrt n ≤ ((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  have freq := sublinear_radius_law hk (normal_excess z) (normal_radius z) (excess_growth hz)
    (excess_sublinear hz.le) (Eventually.of_forall (normal_equation hz.le)) he
  have low := (tendsto_order.mp ((radius_frequency hz.le).pow K)).1 α hm
  filter_upwards [low,(tendsto_order.mp freq).2 1 zero_lt_one] with n mass rare
  obtain ⟨b,good⟩ := good_frame rare
  obtain ⟨c,flat⟩ := density_transfer b α mass.le
  have ratio := (good c ∅ (by simp)).1
  have pos : (0:ℝ)<normal_excess z n :=
    (mul_nonneg hz.le (Real.sqrt_nonneg _)).trans_lt (excess_bounds hz.le n).1
  have lo := (le_div_iff₀ (mul_pos (show (0:ℝ)<K by exact_mod_cast hk) pos)).mp ratio
  have gap := Nat.sub_le_sub_left flat n
  calc
    (1-ε)*(K:ℝ)*z*Real.sqrt n = ((1-ε)*K)*(z*Real.sqrt n) := by ring
    _ ≤ ((1-ε)*K)*(normal_excess z n:ℝ) := mul_le_mul_of_nonneg_left (excess_bounds hz.le n).1.le (by positivity)
    _ ≤ _ := (by simpa [mul_assoc] using lo : ((1-ε)*K)*(normal_excess z n:ℝ) ≤ _)
    _ ≤ _ := by exact_mod_cast gap

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.density_obstruction
