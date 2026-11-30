import Green51NecessaryThinningSupply

/-! # The full interval down to zero has an exact supply criterion -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem critical_iff (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop) (gt : Tendsto t atTop atTop)
    (sizes : ∀ᶠ i in atTop,t i≤ s i ∧ s i≤2^(n i)) {nu : ℝ} (pos : 0<nu)
    (mass : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(n i))) atTop (𝓝 nu)) :
    (∀ ε : ℝ, 0<ε → Tendsto (fun i => ((spectrum_failures (n i) (s i) (t i) 0 (1-exp (-nu)) ε).card:ℝ)/
      ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0)) ↔ Tendsto (fun i => (s i:ℝ)/t i) atTop atTop := by
  constructor
  · intro law
    have sp := ((tendsto_atTop.mp gt) 1).and sizes
    have small := mass.eventually_const_lt (by linarith : nu/2<nu)
    apply supply_from_spectrum n s t gn (sp.mono (fun i h => ⟨h.1,h.2⟩)) pos _ (by have := exp_lt_one_iff.mpr (neg_neg_of_pos pos);linarith) law
    filter_upwards [small] with i h
    rw [lt_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro supply ε ep
    exact original n s t gn gt pos mass (sizes.mono fun i h => h.2) supply ep

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.critical_iff
