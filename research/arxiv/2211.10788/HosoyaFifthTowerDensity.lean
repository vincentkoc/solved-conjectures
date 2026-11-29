import HosoyaFifthTowerGroupMean
import HosoyaFifthTowerTruncations
import HosoyaPrimaryTowerDensity

/-! Exact first-failure and full-tower densities for the auxiliary prime five. -/
namespace Arxiv.«2211.10788».FifthTower
open Filter Topology Finset Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open PrimaryObstructions
open scoped Classical
noncomputable section

theorem first_mean (A : PrimeAverage) (e : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if firstFailure e p then (1:ℝ) else 0))
      atTop (𝓝 (firstMass e)) := by
  let : Normal ℚ (FieldAt e) := Polynomial.SplittingField.instNormal _
  have law := observable_mean A (form ℤ e) (FieldAt e) (good e) weight
  rw [fixed_mean] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => weight (fun i => primeRoots (form ℤ e i) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  exact prime_weight hp e

def finiteMass (r : ℕ) : ℝ := (5/124)*(1-(1/125)^r)

private theorem step (r : ℕ) : finiteMass (r+1)=finiteMass r+firstMass r := by
  unfold finiteMass firstMass
  rw [pow_succ]
  ring

theorem trunc_mean (A : PrimeAverage) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if trunc r p then (1:ℝ) else 0))
      atTop (𝓝 (finiteMass r)) := by
  induction r with
  | zero =>
    have z : (fun p => if trunc 0 p then (1:ℝ) else 0)=0 := by funext p; simp [trunc_zero]
    rw [show finiteMass 0=0 by norm_num [finiteMass]]
    simp only [z,map_zero]
    exact tendsto_const_nhds
  | succ r ih =>
    let old := fun p => if trunc r p then (1:ℝ) else 0
    let fresh := fun p => if firstFailure r p then (1:ℝ) else 0
    have lim : Tendsto (fun X => A.avg X (old+fresh)) atTop (𝓝 (finiteMass (r+1))) := by
      simp only [map_add,step]
      exact ih.add (first_mean A r)
    apply CollisionLaw.mean_of_change A (b:=old+fresh) 11 _ lim
    intro p hp pr
    let : Fact p.Prime := ⟨pr⟩
    change (if trunc (r+1) p then (1:ℝ) else 0)=old p+fresh p
    rw [trunc_succ hp]
    by_cases a : firstFailure r p
    · simp [old,fresh,a,first_disjoint a]
    · simp [old,fresh,a]

private theorem count_mean (pit : GapDensity.DegreeOnePrimeIdealTheorem)
    (P : ℕ → Prop) (v : ℝ)
    (h : Tendsto (fun X => (GapDensity.countingAverage pit).avg X (fun p => if P p then (1:ℝ) else 0))
      atTop (𝓝 v)) : Tendsto (share P) atTop (𝓝 v) := by
  apply h.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if P p then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp [share,div_eq_inv_mul]

theorem first_count_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) (e : ℕ) :
    Tendsto (share (firstFailure e)) atTop (𝓝 (firstMass e)) :=
  count_mean pit _ _ (first_mean (GapDensity.countingAverage pit) e)

theorem finite_value (pit : GapDensity.DegreeOnePrimeIdealTheorem) (r : ℕ) :
    finiteDensity {five} r=finiteMass r :=
  tendsto_nhds_unique (finite_density_of_pit {five} r pit)
    (count_mean pit (trunc r) _ (trunc_mean (GapDensity.countingAverage pit) r))

theorem tower_value (pit : GapDensity.DegreeOnePrimeIdealTheorem) : towerDensity {five}=5/124 := by
  have truncs := truncations_tendsto_of_pit pit {five}
  rw [show finiteDensity {five}=finiteMass from funext (finite_value pit)] at truncs
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/125:ℝ)) (by norm_num)
  have lim := (tendsto_const_nhds (x:=(5/124:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub geo)
  simpa only [sub_zero,mul_one] using tendsto_nhds_unique truncs lim

#print axioms first_mean
#print axioms trunc_mean
#print axioms first_count_of_pit
#print axioms finite_value
#print axioms tower_value
end
end Arxiv.«2211.10788».FifthTower
