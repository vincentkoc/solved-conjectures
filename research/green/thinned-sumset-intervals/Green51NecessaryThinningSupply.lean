import Green51VanishingThinningFloor

/-! # Reaching zero density requires a growing supply at critical or larger sizes -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem floor_for_spectrum (n s t : ℕ) {u : ℝ} (uz : 0≤u) (ε : ℝ) :
    floor_failures n s t ε ⊆ spectrum_failures n s t 0 u ε := by
  intro A h
  obtain ⟨mem,none⟩ := mem_sdiff.mp h
  refine mem_filter.mpr ⟨mem,0,le_rfl,uz,?_⟩
  intro B sub bt
  rw [sub_zero,abs_of_nonneg (by positivity)]
  by_contra! tooSmall
  exact none (mem_filter.mpr ⟨mem,B,sub,bt,tooSmall.le⟩)

theorem supply_from_spectrum (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop)
    (sizes : ∀ᶠ i in atTop, 0<t i ∧ t i≤ s i ∧ s i≤2^(n i)) {c u : ℝ} (cp : 0<c)
    (rich : ∀ᶠ i in atTop,c≤(t i:ℝ)^2/(2:ℝ)^(n i)) (up : 0≤u)
    (law : ∀ ε : ℝ, 0<ε → Tendsto (fun i => ((spectrum_failures (n i) (s i) (t i) 0 u ε).card:ℝ)/
      ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (s i:ℝ)/t i) atTop atTop := by
  have low := (original_iff n s t gn sizes).mp (fun ε ep => by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (law ε ep)
    · exact Eventually.of_forall fun i => by positivity
    · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
        (by exact_mod_cast card_le_card (floor_for_spectrum (n i) (s i) (t i) up ε)) (by positivity))
  apply tendsto_atTop.mpr
  intro M
  let Q := |M|+1
  have qpos : 0<Q := by dsimp [Q];positivity
  have tiny := low.eventually_lt_const (show 0< min c (1/Q) by positivity)
  filter_upwards [tiny,rich,sizes] with i p cap sz
  have second : (t i:ℝ)/s i<1/Q := by
    rcases min_lt_iff.mp p with a|b
    · exact False.elim ((not_lt.mpr cap) (a.trans_le (min_le_left ..)))
    · exact b.trans_le (min_le_right ..)
  have tp : (0:ℝ)<t i := by exact_mod_cast sz.1
  have sp : (0:ℝ)< s i := by exact_mod_cast sz.1.trans_le sz.2.1
  have h := (div_lt_div_iff₀ sp qpos).mp second
  apply (le_div_iff₀ tp).mpr
  have ml : M≤Q := by dsimp [Q];linarith only [le_abs_self M]
  nlinarith only [h,mul_le_mul_of_nonneg_right ml tp.le]

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.floor_for_spectrum
#print axioms Green51ThinnedSumsetInterval.supply_from_spectrum
