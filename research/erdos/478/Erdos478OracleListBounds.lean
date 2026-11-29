import Erdos478MovingForecastLists
import Erdos478ForecastListCutoffs

/-! # Cube-root upper bound on the mass captured by adaptive forecast lists -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights GapSieve GapDensity SplittingDensity FirstCollision
open scoped Classical
noncomputable section

/-- Upper logarithmic growth exponent for the number of indices in a list. -/
def listExponent (L : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ τ : ℝ, α<τ → ∀ᶠ J : ℕ in atTop, (L J:ℝ)≤(J:ℝ)^τ

theorem polynomial_list_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {L : ℕ → ℕ} {α R : ℝ} (hα : 0≤α) (h1 : α<1) (size : listExponent L α) (hR : α^(1/3:ℝ)<R) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Fin (L J) → Forecast,
      fraction X (covered P (eligible J))<R := by
  have close := ((continuous_rpow_const (by norm_num : 0≤(1/3:ℝ))).tendsto α).eventually_lt_const hR
  have large : ∀ᶠ x in 𝓝[>] α, α<x := self_mem_nhdsWithin
  have small : ∀ᶠ x in 𝓝 α, x<1 := Iio_mem_nhds h1
  obtain ⟨β,lo,hi,bR⟩ := (large.and ((small.and close).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨τ,aτ,τb⟩ := exists_between lo
  have bp := hα.trans_lt lo
  exact moving_list_bound pit input (listCut_growth bp) tendsto_id (listCut_le hi.le) bp hi
    (log_listCut bp) (list_cut_fee bp τb (size τ aτ)) bR

/-- The oracle chooses an index after seeing the whole prime and its factorial
image. It can be a different function at every pair of cutoffs. -/
theorem oracle_list_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {L : ℕ → ℕ} {α R : ℝ} (hα : 0≤α) (h1 : α<1) (size : listExponent L α) (hR : α^(1/3:ℝ)<R) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (P : Fin (L J) → Forecast) (oracle : ℕ → Fin (L J)),
      fraction X (fun p => primeErrors (eligible J) (P (oracle p)) p=0)<R := by
  filter_upwards [polynomial_list_bound pit input hα h1 size hR] with J hJ
  filter_upwards [hJ] with X hX
  intro P oracle
  exact (prime_fraction_mono X (fun p _ h => show covered P (eligible J) p from ⟨oracle p,h⟩)).trans_lt (hX P)

#print axioms listExponent
#print axioms polynomial_list_bound
#print axioms oracle_list_bound
end
end Erdos478.CollisionPatterns
