import Green51TriplePowerMinimax

/-! # Different logarithmic limits for the guaranteed hyperplane count -/

open scoped Pointwise

open Filter Green51PopularHyperplanes Green51UnevenAddresses
open scoped Topology
namespace Green51CircuitQuantization

theorem secondary_first : Tendsto (fun d : ℕ => secondary (2^d+d)) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ inv
  filter_upwards [eventually_ge_atTop 5] with d hd
  have bounds := first_family hd
  rw [Real.dist_eq,secondary,address_log]
  have pos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  apply abs_le.mpr
  constructor
  · apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ pos).mpr
    field_simp [pos.ne']
    linarith only [bounds.1]
  · apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ pos).mpr
    field_simp [pos.ne']
    linarith only [bounds.2]

theorem secondary_second : Tendsto (fun d : ℕ => secondary (3*2^d)) atTop (𝓝 2) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have inv : Tendsto (fun d : ℕ => (1:ℝ)/d) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have top : Tendsto (fun d : ℕ => ((Nat.log 2 d:ℝ)+11)/d) atTop (𝓝 0) := by
    have z := floor_limit.add (inv.const_mul 11)
    simpa [div_eq_mul_inv,add_mul] using z
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ top
  filter_upwards [eventually_ge_atTop 16] with d hd
  have bounds := second_family hd
  rw [Real.dist_eq,secondary,triple_log,Nat.cast_add,Nat.cast_one]
  have pos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have pp : 0<(d:ℝ)+1 := by linarith
  have ll : 0≤(Nat.log 2 d:ℝ) := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor
  · apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ pp).mpr
    field_simp [pos.ne']
    nlinarith only [mul_le_mul_of_nonneg_right bounds.1 pos.le,ll,pos]
  · apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ pp).mpr
    field_simp [pos.ne']
    nlinarith only [mul_le_mul_of_nonneg_right bounds.2 pos.le,ll,pos,mul_nonneg ll pos.le]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.secondary_first
#print axioms Green51CircuitQuantization.secondary_second
