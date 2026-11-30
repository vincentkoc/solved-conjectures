import Green51CriticalThinningInterval
import Green51DenseSliceSaturation

/-! # Every density from zero to one for supercritical subsamples -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51HereditaryEditRadius Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem supercritical_forward (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop) (gt : Tendsto t atTop atTop)
    (sizes : ∀ᶠ i in atTop,t i≤ s i ∧ s i≤2^(n i))
    (mass : Tendsto (fun i => (t i:ℝ)^2/(2:ℝ)^(n i)) atTop atTop)
    (supply : Tendsto (fun i => (s i:ℝ)/t i) atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((spectrum_failures (n i) (s i) (t i) 0 1 ε).card:ℝ)/
      ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0) := by
  have positive := (tendsto_atTop.mp gt) 1
  have room := sizes.mono (fun i h => h.1.trans h.2)
  have rat : Tendsto (fun i => (t i:ℝ)/s i) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp supply
    change Tendsto (fun i => ((s i:ℝ)/t i)⁻¹) atTop (𝓝 0) at h
    simpa only [inv_div] using h
  have low : Tendsto (fun i => floor_scale (n i) (s i) (t i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rat (fun i => by unfold floor_scale;positivity) (fun i => min_le_right ..)
  have small := uniform_vanishing n s t gn (positive.and sizes) low (show 0<ε/2 by positivity)
  have large := typical_saturation n t gt room mass ep
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds large
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [sizes,small,rat.eventually_lt_const ep,positive] with i sz floor step tp
    let D := saturation_failures (n i) (t i) ε
    have sp : 0<(s i:ℝ) := by exact_mod_cast (show 0< s i from tp.trans sz.1)
    have mesh : (t i:ℝ)/(2:ℝ)^(n i)<ε := (div_le_div_of_nonneg_left (by positivity) sp (by exact_mod_cast sz.2)).trans_lt step
    have inc : spectrum_failures (n i) (s i) (t i) 0 1 ε ⊆ forced_slices (n i) (s i) (t i) D := by
      intro P h
      obtain ⟨mem,z,zp,zu,all⟩ := mem_filter.mp h
      have hit : P∈small_thinnings (n i) (s i) (t i) (ε/2) := by
        by_contra no
        have off : P∈floor_failures (n i) (s i) (t i) (ε/2) := mem_sdiff.mpr ⟨mem,no⟩
        rw [floor] at off;exact notMem_empty _ off
      obtain ⟨_,A,ap,at',av⟩ := mem_filter.mp hit
      refine mem_filter.mpr ⟨mem,?_⟩
      intro B hB
      obtain ⟨bp,bt⟩ := mem_powersetCard.mp hB
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,bt⟩,?_⟩
      by_contra! above
      have hi : z-ε<((B+B).card:ℝ)/(2:ℝ)^(n i) := by linarith only [above,zu]
      have lo : ((A+A).card:ℝ)/(2:ℝ)^(n i)<z+ε := by linarith only [av,zp,ep]
      obtain ⟨C,cp,ct,v⟩ := normalized_mesh ap bp at' bt ep lo hi mesh
      exact (not_le.mpr v) (all C cp ct)
    have nested := nested_fraction (n i) (s i) (t i) sz.1 sz.2 D (filter_subset ..)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inc) (by positivity)).trans nested

theorem supercritical_iff (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop) (gt : Tendsto t atTop atTop)
    (sizes : ∀ᶠ i in atTop,t i≤ s i ∧ s i≤2^(n i))
    (mass : Tendsto (fun i => (t i:ℝ)^2/(2:ℝ)^(n i)) atTop atTop) :
    (∀ ε : ℝ, 0<ε → Tendsto (fun i => ((spectrum_failures (n i) (s i) (t i) 0 1 ε).card:ℝ)/
      ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0)) ↔ Tendsto (fun i => (s i:ℝ)/t i) atTop atTop := by
  constructor
  · exact supply_from_spectrum n s t gn (((tendsto_atTop.mp gt) 1).and sizes) (by norm_num : (0:ℝ)<1)
      ((tendsto_atTop.mp mass) 1) (by norm_num)
  · intro h ε ep
    exact supercritical_forward n s t gn gt sizes mass h ep

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.supercritical_forward
#print axioms Green51ThinnedSumsetInterval.supercritical_iff
