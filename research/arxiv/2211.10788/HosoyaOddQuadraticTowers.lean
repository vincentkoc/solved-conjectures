import HosoyaOddQuadraticTruncations
import HosoyaOddEulerValues

/-! Relative prime counts for the quadratic obstruction joined to complete odd-primary towers. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
open Finset Filter Topology PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def joined (P : ℕ → Prop) (p : ℕ) : Prop := JointExclusion.quadraticObstruction p ∨ P p

theorem bounded_share (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (r : ℕ) : Tendsto (share (joined (boundedFailure s (r+1)))) atTop
      (𝓝 (1-survival s (fun l => truncMass l (r+1)))) := by
  let A := GapDensity.countingAverage pit
  let P := joined (boundedFailure s (r+1))
  let keep := fun p => if P p then (0:ℝ) else 1
  have eq : (fun p => if P p then (1:ℝ) else 0)=1-keep := by
    funext p
    by_cases h : P p <;> simp [keep,h]
  apply share_of_mean
  change Tendsto (fun X => A.avg X (fun p => if P p then (1:ℝ) else 0)) atTop _
  simp only [eq,map_sub]
  have hk : keep=(fun p => if JointExclusion.quadraticObstruction p ∨ boundedFailure s (r+1) p then 0 else 1) := by
    funext p
    unfold keep P joined
    split_ifs <;> rfl
  rw [hk]
  exact (constant_mean A).sub (truncated_survival A s odd r)

private theorem indicator (P : ℕ → Prop) (X : ℕ) :
    share P X=(∑ p ∈ X.primesLE,if P p then (1:ℝ) else 0)/X.primeCounting := by
  rw [←sum_filter]; simp [share]

private theorem transfer (s : Finset Nat.Primes) (r X : ℕ) :
    share (joined (boundedFailure s r)) X ≤ share (joined (towerFailure s)) X ∧
      share (joined (towerFailure s)) X ≤ share (joined (boundedFailure s r)) X+
      (share (towerFailure s) X-share (boundedFailure s r) X) := by
  constructor
  · exact share_mono (fun _ _ h => h.imp_right bounded_le_tower) _
  rw [←add_sub_assoc,le_sub_iff_add_le]
  simp only [indicator,←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  by_cases short : boundedFailure s r p
  · have long := bounded_le_tower short
    simp [joined,short,long]
  · simp only [short,joined,or_false,if_false,add_zero]
    by_cases a : JointExclusion.quadraticObstruction p <;> by_cases b : towerFailure s p <;> norm_num [a,b]

private theorem survival_limit (s : Finset Nat.Primes) :
    Tendsto (fun r => survival s (fun l => truncMass l (r+1))) atTop (𝓝 (survival s fullMass)) := by
  have loc (l : Nat.Primes) : Tendsto (fun r => mass s (fun l => truncMass l (r+1)) l) atTop
      (𝓝 (mass s fullMass l)) := by
    by_cases h : l∈s
    · simp only [mass,if_pos h]
      exact (truncMass_tendsto l.property).comp (tendsto_add_atTop_nat 1)
    · simp only [mass,if_neg h]
      exact tendsto_const_nhds
  have keep (l : Nat.Primes) := (tendsto_const_nhds (x:=(1:ℝ))).sub (loc l)
  have twistlim (l : Nat.Primes) : Tendsto (fun r => if l=five ∨ l=eleven then
      -mass s (fun l => truncMass l (r+1)) l else 1-mass s (fun l => truncMass l (r+1)) l) atTop
      (𝓝 (if l=five ∨ l=eleven then -mass s fullMass l else 1-mass s fullMass l)) := by
    split_ifs with tag
    · exact (loc l).neg
    · exact keep l
  exact (((tendsto_const_nhds (x:=(3:ℝ))).mul (tendsto_finsetProd _ (fun l _ => keep l))).add
    (tendsto_finsetProd _ (fun l _ => twistlim l))).div_const 4

theorem tower_share (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (tower : Tendsto (share (towerFailure s)) atTop (𝓝 (towerDensity s))) :
    Tendsto (share (joined (towerFailure s))) atTop (𝓝 (1-survival s fullMass)) := by
  let V := fun r => 1-survival s (fun l => truncMass l (r+1))
  have lim : Tendsto V atTop (𝓝 (1-survival s fullMass)) := (tendsto_const_nhds.sub (survival_limit s))
  have tail := (truncations_tendsto_of_pit pit s).comp (tendsto_add_atTop_nat 1)
  have upper : Tendsto (fun r => V r+(towerDensity s-finiteDensity s (r+1))) atTop (𝓝 (1-survival s fullMass)) := by
    simpa only [Function.comp_apply,sub_self,add_zero] using lim.add ((tendsto_const_nhds (x:=towerDensity s)).sub tail)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := (lim.eventually_const_lt ha).exists
    filter_upwards [(bounded_share pit s odd r).eventually_const_lt hr] with X hX
    exact hX.trans_le (transfer s (r+1) X).1
  · intro b hb
    obtain ⟨r,hr⟩ := (upper.eventually_lt_const hb).exists
    filter_upwards [((bounded_share pit s odd r).add (tower.sub (finite_density_of_pit s (r+1) pit))).eventually_lt_const hr] with X hX
    exact (transfer s (r+1) X).2.trans_lt hX

#print axioms bounded_share
#print axioms tower_share
end
end Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
