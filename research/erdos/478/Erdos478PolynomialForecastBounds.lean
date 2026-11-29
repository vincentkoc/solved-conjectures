import Erdos478ForecastMajorizationFrequency
import Erdos478PolynomialForecastFee
import Erdos478MovingForecastLists

/-! # Polynomial-size lists cannot predict all factorial-gap collision patterns -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real FirstCollision BinaryGap BandWeights GapSieve GapDensity SplittingDensity ForecastAtoms
open scoped Classical
noncomputable section

/-- The empirical cutoff is simultaneous in every list, even in its cardinality. -/
theorem polynomial_menu_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {α β R : ℝ} (hp : 0<β) (h1 : β<1) (m : ℕ) (gap : α<β*(m:ℝ)) (margin : poissonBelow β m<R) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast),
      (L:ℝ)≤(J:ℝ)^α → fraction X (covered P (eligible J))<R := by
  let H := listCut β
  let maxList := listCut α
  let ε := (R-poissonBelow β m)/2
  have ep : 0<ε := half_pos (sub_pos.mpr margin)
  have cap (J : ℕ) : (maxList J:ℝ)≤(J:ℝ)^α := Nat.floor_le (by positivity)
  have fee := power_list_fee hp m gap (Eventually.of_forall cap)
  have law := poisson_below_limit input (listCut_growth hp) tendsto_id (listCut_le h1.le) hp h1 (log_listCut hp) m
  have ub := (law.add fee).add_const ε
  rw [add_zero] at ub
  have inset : poissonBelow β m+ε<R := by dsimp [ε];linarith only [margin]
  filter_upwards [(listCut_growth hp).eventually_gt_atTop 0,ub.eventually_lt_const inset] with J pos small
  filter_upwards [majorization_frequency pit J ep] with X primeBound
  intro L P budget
  let s := forecastBand (H J) J
  have good (l) (hl : l∈s) := forecastBand_mem.mp hl
  have freq := primeBound L P s (fun l hl => ⟨(good l hl).1,(good l hl).2.1,(good l hl).2.2.1,(good l hl).2.2.2.2⟩)
  have bound := tail_cut s L m (rate_nonneg (H J)) (rate_le_one (H J))
    (fun l hl => inv_anti₀ (by exact_mod_cast pos : (0:ℝ)<H J) (by exact_mod_cast (good l hl).2.2.2.1.le))
  have sub : L ≤ maxList J := Nat.le_floor budget
  have feeLe := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr sub) (pow_nonneg (rate_nonneg (H J)) m)
  have cov := prime_fraction_mono X (fun p _ => band_covered P J (H J) p)
  change fraction X (covered P (eligible J))≤fraction X (covered P s) at cov
  change below s m+(maxList J:ℝ)*rate (H J)^m+ε<R at small
  linarith only [cov,freq,bound,feeLe,small]

#print axioms polynomial_menu_bound
end
end Erdos478.CollisionPatterns
