import Green51SharpSecondaryExtrema
import Green51IntermediateHyperplaneLimits

/-! # Every value between one and two occurs as a logarithmic correction limit -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51CircuitQuantization

theorem range_bounds : atTop.IsBoundedUnder (·≥·) secondary ∧
    atTop.IsBoundedUnder (·≤·) secondary := by
  have bd : ∀ᶠ n : ℕ in atTop, 0≤ secondary n ∧ secondary n≤5 := by
    filter_upwards [secondary_window,eventually_ge_atTop 32] with n w hn
    have h : 1≤Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by norm_num;omega)
    have l : (1:ℝ)≤Nat.log 2 n := by exact_mod_cast h
    have a : (1:ℝ)/(Nat.log 2 n)≤1 := (div_le_iff₀ (by linarith only [l])).mpr (by linarith only [l])
    have b : (3:ℝ)/(Nat.log 2 n)≤3 := (div_le_iff₀ (by linarith only [l])).mpr (by linarith only [l])
    constructor <;> linarith only [w.1,w.2,a,b]
  exact ⟨⟨0,bd.mono fun _ h => h.1⟩,⟨5,bd.mono fun _ h => h.2⟩⟩

theorem cluster_iff (x : ℝ) : MapClusterPt x atTop secondary ↔ x ∈ Set.Icc 1 2 := by
  obtain ⟨infimum,supremum⟩ := extrema
  obtain ⟨lower,upper⟩ := range_bounds
  constructor
  · intro hx
    exact ⟨infimum ▸ hx.liminf_le lower,supremum ▸ hx.le_limsup upper⟩
  · intro hx
    have l : MapClusterPt 1 atTop secondary := infimum ▸ MapClusterPt.liminf upper.isCoboundedUnder_flip lower
    have r : MapClusterPt 2 atTop secondary := supremum ▸ MapClusterPt.limsup lower.isCoboundedUnder_flip upper
    rcases hx.1.eq_or_lt with e | xl
    · simpa only [←e] using l
    rcases hx.2.eq_or_lt with e | xr
    · simpa only [e] using r
    exact intermediate_cluster xl xr l r small_steps

theorem correction_spectrum : {x : ℝ | MapClusterPt x atTop secondary} = Set.Icc 1 2 :=
  Set.ext cluster_iff

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.range_bounds
#print axioms Green51CircuitQuantization.cluster_iff
#print axioms Green51CircuitQuantization.correction_spectrum
