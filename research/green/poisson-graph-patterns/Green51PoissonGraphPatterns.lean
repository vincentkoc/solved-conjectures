import Green51AdaptivePatternDensity

/-! # Products of Poisson edge probabilities for one uniform binary sumset graph -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise

theorem exponential_rate (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) (m : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((pattern_failures (d k) (s k) m lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
      C*exp (-c*((2:ℝ)^(d k)/(s k:ℝ))) := by
  obtain ⟨c,C,hc,hC,edge⟩ := Green51PoissonCayleyMixing.exponential_rate d s gd gs room hl mass
      (show 0<ε/((m:ℝ)+1) by positivity)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [edge] with k hk
  exact (div_le_div_of_nonneg_right (show ((pattern_failures (d k) (s k) m lam ε).card:ℝ)≤
    (Green51PoissonCayleyMixing.cut_failures (d k) (s k) lam (ε/((m:ℝ)+1))).card by
      exact_mod_cast card_le_card (transfer_patterns hl ep)) (by positivity)).trans hk

theorem original (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) (m : ℕ) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((pattern_failures (d k) (s k) m lam ε).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  have lim := Green51PoissonCayleyMixing.original d s gd gs room hl mass (show 0<ε/((m:ℝ)+1) by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun k => by positivity
  · apply Eventually.of_forall;intro k
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (transfer_patterns (n:=d k) (s:=s k) (m:=m) hl ep)) (by positivity)

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.exponential_rate
#print axioms Green51PoissonPatternCounts.original
