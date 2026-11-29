import HosoyaFifthTowerJointFirstCounts

/-! Finite truncations and the transfer from a single tower to its union with
the earlier three divisor tests. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open QuarticTests PrimaryObstructions
open scoped Classical
noncomputable section

def extra (r p : ℕ) := FifthTower.trunc r p ∧ ¬combinedObstruction p
def combined (r p : ℕ) := combinedObstruction p ∨ FifthTower.trunc r p
def allTests (p : ℕ) := combinedObstruction p ∨ towerFailure {FifthTower.five} p

def addedMass (r : ℕ) : ℝ := (55/2232)*(1-(1/125)^r)
def totalMass (r : ℕ) : ℝ := 13/36+addedMass r

private theorem step (r : ℕ) : addedMass (r+1)=addedMass r+freshMass r := by
  unfold addedMass freshMass
  rw [pow_succ]
  ring

theorem extra_mean_trunc (A : PrimeAverage) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if extra r p then (1:ℝ) else 0)) atTop (𝓝 (addedMass r)) := by
  induction r with
  | zero =>
    have z : (fun p => if extra 0 p then (1:ℝ) else 0)=0 := by
      funext p; simp [extra,FifthTower.trunc_zero]
    rw [show addedMass 0=0 by norm_num [addedMass]]
    simp only [z,map_zero]
    exact tendsto_const_nhds
  | succ r ih =>
    let old := fun p => if extra r p then (1:ℝ) else 0
    let hit := fun p => if fresh r p then (1:ℝ) else 0
    have law : Tendsto (fun X => A.avg X (old+hit)) atTop (𝓝 (addedMass (r+1))) := by
      simp only [map_add,step]
      exact ih.add (fresh_mean A r)
    apply CollisionLaw.mean_of_change A (b:=old+hit) 11 _ law
    intro p hp pr
    let : Fact p.Prime := ⟨pr⟩
    change (if extra (r+1) p then (1:ℝ) else 0)=old p+hit p
    by_cases passed : combinedObstruction p
    · simp [extra,fresh,old,hit,passed]
    · simp only [old,hit,extra,fresh,passed,not_false_eq_true,and_true,FifthTower.trunc_succ hp]
      by_cases h : FifthTower.firstFailure r p
      · simp [h,FifthTower.first_disjoint h]
      · simp [h]

private theorem count_mean (pit : GapDensity.DegreeOnePrimeIdealTheorem)
    (P : ℕ → Prop) (v : ℝ)
    (law : Tendsto (fun X => (GapDensity.countingAverage pit).avg X (fun p => if P p then (1:ℝ) else 0))
      atTop (𝓝 v)) : Tendsto (share P) atTop (𝓝 v) := by
  apply law.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if P p then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp [share,div_eq_inv_mul]

theorem fresh_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) (e : ℕ) :
    Tendsto (share (fresh e)) atTop (𝓝 (freshMass e)) :=
  count_mean pit _ _ (fresh_mean (GapDensity.countingAverage pit) e)

private theorem indicator (P : ℕ → Prop) (X : ℕ) :
    share P X=(∑ p ∈ X.primesLE,if P p then (1:ℝ) else 0)/X.primeCounting := by
  rw [←sum_filter]; simp [share]

theorem combined_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) (r : ℕ) :
    Tendsto (share (combined r)) atTop (𝓝 (totalMass r)) := by
  have old := QuarticTests.union_of_pit pit
  have add := count_mean pit _ _ (extra_mean_trunc (GapDensity.countingAverage pit) r)
  change Tendsto (share combinedObstruction) atTop (𝓝 (13/36)) at old
  apply (old.add add).congr
  intro X
  simp only [indicator,←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h : combinedObstruction p <;> simp [h,extra,combined]

theorem transfer (r X : ℕ) :
    share (combined r) X ≤ share allTests X ∧
    share allTests X ≤ share (combined r) X+
      (share (towerFailure {FifthTower.five}) X-share (FifthTower.trunc r) X) := by
  constructor
  · exact share_mono (fun _ _ h => h.imp_right bounded_le_tower) _
  rw [←add_sub_assoc,le_sub_iff_add_le]
  simp only [indicator,←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  by_cases short : FifthTower.trunc r p
  · have long := bounded_le_tower short
    simp [combined,allTests,short,long]
  · simp only [short,combined,allTests,or_false,if_false,add_zero]
    by_cases a : combinedObstruction p <;> by_cases b : towerFailure {FifthTower.five} p <;> norm_num [a,b]

#print axioms fresh_of_pit
#print axioms combined_of_pit
#print axioms transfer
end
end Arxiv.«2211.10788».FifthTowerJoint
