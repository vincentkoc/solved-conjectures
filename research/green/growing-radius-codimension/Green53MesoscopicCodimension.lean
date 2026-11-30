import Green53RadiusConcentration
import Green53LogRadiusLimits

/-! # Relative codimension throughout the growing-radius window -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical

def relative_geometry {K n : ℕ} (b : Fin K→Frame n) (s₀ : ℕ) (ε : ℝ) : Prop :=
  ∀ s≥s₀,∀ R,n+s=2*(R+1) → radius_scale K*2^(K*s)≤n →
    ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),2*T.card<2^(n/4) →
      let ratio := ((n-radius_dimension b c R T:ℕ):ℝ)/((K:ℝ)*s)
      1-ε≤ratio ∧ ratio≤1

theorem relative_comparison {K : ℕ} (hk : 0<K) {ε : ℝ} (pos : 0<ε) :
    ∃ s₀ : ℕ,∀ n (b : Fin K→Frame n),uniform_geometry b → relative_geometry b s₀ ε := by
  obtain ⟨N,lim⟩ := eventually_atTop.mp ((tendsto_order.mp relative_bits).2 ε pos)
  refine ⟨max N 3,?_⟩
  intro n b good s hs R rad schedule c T small
  have en := (le_max_right N 3).trans hs
  obtain ⟨lo,hi⟩ := good s R en rad schedule c T small
  obtain ⟨low,high⟩ := budget_ratio hk en _ lo hi
  exact ⟨(sub_le_sub_left (lim s ((le_max_left N 3).trans hs)).le 1).trans low,high⟩

theorem relative_frequency {K : ℕ} (hk : 0<K) {ε : ℝ} (pos : 0<ε) :
    ∃ s₀ : ℕ,Tendsto (fun n => fail_share K n (fun b => relative_geometry b s₀ ε)) atTop (𝓝 0) := by
  obtain ⟨s₀,comp⟩ := relative_comparison hk pos
  refine ⟨s₀,squeeze_zero (fun n => by unfold fail_share; positivity) (fun n => ?_) (radius_exceptions hk)⟩
  rw [failure_mass,failure_mass]
  exact mass_mono fun b no good => no (comp n b good)

theorem moving_radius {K : ℕ} (hk : 0<K) (s R : ℕ→ℕ)
    (grow : Tendsto s atTop atTop) (rad : ∀ᶠ n in atTop,n+s n=2*(R n+1))
    (schedule : ∀ᶠ n in atTop,radius_scale K*2^(K*s n)≤n) {ε : ℝ} (pos : 0<ε) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) →
      let ratio := ((n-radius_dimension b c (R n) T:ℕ):ℝ)/((K:ℝ)*s n)
      1-ε≤ratio ∧ ratio≤1)) atTop (𝓝 0) := by
  obtain ⟨s₀,small⟩ := relative_frequency hk pos
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ small
  filter_upwards [rad,schedule,tendsto_atTop.mp grow s₀] with n eqn size large
  rw [failure_mass,failure_mass]
  exact mass_mono fun b no ok => no (ok (s n) large (R n) eqn size)

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.relative_geometry
#print axioms Green53GrowingRadiusCodimension.relative_comparison
#print axioms Green53GrowingRadiusCodimension.relative_frequency
#print axioms Green53GrowingRadiusCodimension.moving_radius
