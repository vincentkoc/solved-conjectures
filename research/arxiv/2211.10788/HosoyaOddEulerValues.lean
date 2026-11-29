import HosoyaOddJointTruncations

/-! Finite Euler products for Hosoya exclusions at odd auxiliary primes. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Filter Topology PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

theorem share_of_mean (pit : GapDensity.DegreeOnePrimeIdealTheorem) (P : ℕ → Prop) (v : ℝ)
    (h : Tendsto (fun X => (GapDensity.countingAverage pit).avg X (fun p => if P p then (1:ℝ) else 0))
      atTop (𝓝 v)) : Tendsto (share P) atTop (𝓝 v) := by
  apply h.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if P p then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp [share,div_eq_inv_mul]

theorem finite_euler_value (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (r : ℕ) :
    finiteDensity s r=1-∏ l∈s, (1-truncMass l.val r) := by
  let A := GapDensity.countingAverage pit
  let hit := fun p => if boundedFailure s r p then (1:ℝ) else 0
  let keep := fun p => if boundedFailure s r p then (0:ℝ) else 1
  have eq : hit=1-keep := by funext p; by_cases h : boundedFailure s r p <;> simp [hit,keep,h]
  apply tendsto_nhds_unique (finite_density_of_pit s r pit)
  apply share_of_mean
  change Tendsto (fun X => A.avg X hit) atTop _
  simp only [eq,map_sub]
  have lim := (constant_mean A).sub (survival_mean A s odd r)
  rw [←prod_coe_sort s (fun l : Nat.Primes => 1-truncMass l.val r)]
  exact lim

theorem tower_euler_value (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) : towerDensity s=1-∏ l∈s, (1-fullMass l.val) := by
  have finite := truncations_tendsto_of_pit pit s
  have all : finiteDensity s=(fun r => 1-∏ l∈s, (1-truncMass l.val r)) := funext (finite_euler_value pit s odd)
  rw [all] at finite
  have lim := tendsto_finsetProd s (fun l _ => (tendsto_const_nhds (x:=(1:ℝ))).sub (truncMass_tendsto l.property))
  exact tendsto_nhds_unique finite ((tendsto_const_nhds (x:=(1:ℝ))).sub lim)

#print axioms finite_euler_value
#print axioms tower_euler_value
end
end Arxiv.«2211.10788».OddHosoyaAction
