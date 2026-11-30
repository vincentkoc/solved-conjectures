import Green51SquareRootDensityBoundary
import Green51SmallExponentialRates

/-! # A convex limiting dimension for the unrestricted Green sumset extremum -/

open scoped Pointwise

open Set Filter Topology
namespace Green51ExponentialDensityRate

theorem original : ∃ f : ℝ→ℝ,ConvexOn ℝ (Ici 0) f ∧ AntitoneOn f (Ici 0) ∧
    (∀ h : ℝ,0<h → ∀ α : ℕ→ℝ,(∀ᶠ n in atTop,0<α n) →
      Tendsto (fun n : ℕ => Real.log (1/α n)/n) atTop (𝓝 h) →
      Tendsto (fun n : ℕ => (Green51.guaranteedMaxCosetDim n (α n):ℝ)/n) atTop (𝓝 (f h))) ∧
    (∀ h : ℝ,Real.log 2/2≤h → f h=0) ∧
    ∃ c h₀ : ℝ,0<c ∧ 0<h₀ ∧ ∀ h : ℝ,0<h → h<h₀ → c*Real.sqrt (h*Real.log (1/h))≤1-f h := by
  refine ⟨dimension_rate,rate_convex,?_,fun _ hp => moving_densities hp,fun _ high => square_root_boundary high,small_exponential_rates⟩
  intro a ha b _ ab
  exact rate_antitone ha ab

theorem boundary {α : ℕ→ℝ} (pos : ∀ᶠ n in atTop,0<α n)
    (size : Tendsto (fun n : ℕ => Real.log (1/α n)/n) atTop (𝓝 (Real.log 2/2))) :
    Tendsto (fun n : ℕ => (Green51.guaranteedMaxCosetDim n (α n):ℝ)/n) atTop (𝓝 0) := by
  rw [←square_root_boundary (h:=Real.log 2/2) le_rfl]
  exact moving_densities (by positivity) α pos size

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.original
#print axioms Green51ExponentialDensityRate.boundary
