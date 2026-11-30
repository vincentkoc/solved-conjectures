import HarmonicValuationLogBlocks
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Cesàro limits for logarithmic harmonic valuation tails -/

open Filter Finset
open scoped Topology

namespace EswarathasanLevineConjecture.ValuationLevels

theorem weight_per_scale {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Tendsto (fun j : ℕ => tailWeight p k (p^(k+j))/(j:ℝ)) atTop (𝓝 (logMass p k)) := by
  have h := (scale_weight hp k).cesaro
  have b := tendsto_const_div_atTop_nhds_zero_nat (tailWeight p k (p^k))
  have t := h.add b
  rw [add_zero] at t
  apply t.congr
  intro j
  have tel := Finset.sum_range_sub (fun i : ℕ => tailWeight p k (p^(k+i))) j
  simp only [Nat.add_zero,←Nat.add_assoc] at tel
  change (j:ℝ)⁻¹ * (∑ i ∈ Finset.range j, (tailWeight p k (p^(k+i+1))-tailWeight p k (p^(k+i))))+
    tailWeight p k (p^k)/j=_
  rw [tel]
  ring

theorem all_powers_weight {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Tendsto (fun m : ℕ => tailWeight p k (p^m)/(m:ℝ)) atTop (𝓝 (logMass p k)) := by
  rw [←tendsto_add_atTop_iff_nat k]
  have correction : Tendsto (fun j : ℕ => (1:ℝ)+(k:ℝ)/j) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)).const_add 1
  have t := (weight_per_scale hp k).div correction (by norm_num)
  rw [div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have jpos : 0<(j:ℝ) := by exact_mod_cast hj
  change (tailWeight p k (p^(k+j))/(j:ℝ))/(1+(k:ℝ)/j)=tailWeight p k (p^(j+k))/((j+k:ℕ):ℝ)
  rw [Nat.add_comm j k]
  push_cast
  field_simp
  <;> ring

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.weight_per_scale
#print axioms EswarathasanLevineConjecture.ValuationLevels.all_powers_weight
