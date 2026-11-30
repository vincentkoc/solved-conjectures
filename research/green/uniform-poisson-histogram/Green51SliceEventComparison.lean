import Green51SliceEventMass
import Green51FiniteMassComparison

/-! # Uniform finite-event comparison on a fixed-cardinality slice -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51PopularLayers Green51UniformSliceConcentration
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def atypical (n s : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ J : Finset ℕ, ε≤|empirical_event A J-∑ j∈J,poisson_mass lam j|

theorem empirical_typical {n s m : ℕ} {lam ε δ : ℝ} (hl : 0≤lam) (dp : 0≤δ)
    (tail : 1-ε/4≤∑ j∈range m,poisson_mass lam j)
    (budget : ε/4+2*(m:ℝ)*(3*δ)<ε)
    (means : ∀ j∈range m, |empirical_mean n s j-poisson_mass lam j|≤δ) :
    atypical n s lam ε⊆full_failures n s (δ*(2:ℝ)^n) := by
  classical
  intro A hA
  obtain ⟨mem,J,bad⟩ := mem_filter.mp hA
  by_contra good
  have close (j : ℕ) (hj : j∈range m) : |empirical_mass A j-poisson_mass lam j|≤3*δ := by
    have e := uniform_atom_error A mem good j
    have f : 2*(δ*(2:ℝ)^n)/(2:ℝ)^n=2*δ := by field_simp
    rw [f] at e
    linarith only [e,means j hj,abs_sub_le (empirical_mass A j) (empirical_mean n s j) (poisson_mass lam j)]
  have all := finite_mass_comparison (empirical_mass A) (poisson_mass lam)
    (fun j => by unfold empirical_mass;positivity) (fun j => by unfold poisson_mass;positivity)
    (empirical_cap A) (poisson_cap hl) (range m) (by positivity) close tail J
  rw [mass_on,card_range] at all
  linarith

theorem comparison_event (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop, s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ k in atTop,
      atypical (d k) (s k) lam ε⊆full_failures (d k) (s k) (δ*(2:ℝ)^(d k)) := by
  have ht := (poisson_partial lam).eventually (lt_mem_nhds (show 1-ε/4<1 by linarith))
  obtain ⟨m,hm⟩ := ht.exists
  let δ := ε/(16*((m:ℝ)+1))
  have dp : 0<δ := by dsimp [δ];positivity
  have budget : ε/4+2*(m:ℝ)*(3*δ)<ε := by
    dsimp [δ];field_simp
    nlinarith only [ep,mul_nonneg ep.le (show 0≤(m:ℝ) by positivity)]
  refine ⟨δ,dp,?_⟩
  have means : ∀ᶠ k in atTop, ∀ j∈range m, |empirical_mean (d k) (s k) j-poisson_mass lam j|<δ := by
    rw [eventually_all_finset]
    intro j _
    simpa only [Real.dist_eq,poisson_mass] using Metric.tendsto_nhds.mp (expected_atom d s gd gs room mass j) δ dp
  filter_upwards [means] with k hk
  exact empirical_typical hl dp.le (le_of_lt hm) budget (fun j hj => (hk j hj).le)

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.atypical
#print axioms Green51SlicePoissonHistogram.empirical_typical
#print axioms Green51SlicePoissonHistogram.comparison_event
