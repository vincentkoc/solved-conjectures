import HosoyaOddQuarticTruncations
import HosoyaOddQuadraticTowers

/-! Joint frequencies for the quadratic, quartic, and complete selected odd-primary towers. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
open Finset Filter Topology PrimaryObstructions Erdos478 Erdos478.RootMoments QuadraticCRT
open scoped Classical
noncomputable section

def additional (P : ℕ → Prop) (p : ℕ) := extraObstruction p ∧ ¬P p
def combined (P : ℕ → Prop) (p : ℕ) := JointExclusion.quadraticObstruction p ∨ QuarticTests.quarticObstruction p ∨ P p

private theorem indicator (P : ℕ → Prop) (X : ℕ) :
    share P X=(∑ p ∈ X.primesLE,if P p then (1:ℝ) else 0)/X.primeCounting := by
  rw [←sum_filter]; simp [share]

private theorem separate (P : ℕ → Prop) (X : ℕ) :
    share (combined P) X=share (joined P) X+share (additional P) X := by
  simp only [indicator,←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases q : JointExclusion.quadraticObstruction p <;> by_cases f : QuarticTests.quarticObstruction p <;>
    by_cases a : P p <;> simp [combined,joined,additional,extraObstruction,q,f,a]

private theorem transfer (s : Finset Nat.Primes) (r X : ℕ) :
    share (additional (towerFailure s)) X ≤ share (additional (boundedFailure s r)) X ∧
    share (additional (boundedFailure s r)) X ≤ share (additional (towerFailure s)) X +
      (share (towerFailure s) X-share (boundedFailure s r) X) := by
  constructor
  · exact share_mono (fun _ _ h => ⟨h.1,fun short => h.2 (bounded_le_tower short)⟩) _
  rw [←add_sub_assoc,le_sub_iff_add_le]
  simp only [indicator,←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  by_cases short : boundedFailure s r p
  · have long := bounded_le_tower short
    simp [additional,short,long]
  · by_cases long : towerFailure s p <;> by_cases e : extraObstruction p <;> norm_num [additional,short,long,e]

theorem residual_limit (s : Finset Nat.Primes) :
    Tendsto (fun r => residual s (fun l => truncMass l (r+1))) atTop (𝓝 (residual s fullMass)) := by
  have loc (l : Nat.Primes) := (truncMass_tendsto l.property).comp (tendsto_add_atTop_nat 1)
  have factor (l : Nat.Primes) : Tendsto (fun r => localPass (fun k => truncMass k (r+1)) l) atTop (𝓝 (localPass fullMass l)) := by
    unfold localPass
    split_ifs
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (loc l))
    · exact tendsto_const_nhds.sub (loc l)
  exact (tendsto_finsetProd s (fun l _ => factor l)).div_const 32

private theorem bounded_additional (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) :
    Tendsto (share (additional (boundedFailure s (r+1)))) atTop (𝓝 (residual s (fun l => truncMass l (r+1)))) := by
  apply share_of_mean
  let P := additional (boundedFailure s (r+1))
  have eq : (fun p => if P p then (1:ℝ) else 0)=
      (fun p => if extraObstruction p ∧ ¬boundedFailure s (r+1) p then 1 else 0) := by
    funext p
    by_cases h : extraObstruction p ∧ ¬boundedFailure s (r+1) p <;> simp [P,additional,h]
  rw [eq]
  exact truncated_extra (GapDensity.countingAverage pit) s odd h5 h11 r

theorem bounded_combined (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) :
    Tendsto (share (combined (boundedFailure s (r+1)))) atTop
      (𝓝 (1-survival s (fun l => truncMass l (r+1))+residual s (fun l => truncMass l (r+1)))) := by
  exact ((bounded_share pit s odd r).add (bounded_additional pit s odd h5 h11 r)).congr
    (fun X => (separate _ X).symm)

theorem tower_combined (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (h5 : five∈s) (h11 : eleven∈s)
    (tower : Tendsto (share (towerFailure s)) atTop (𝓝 (towerDensity s))) :
    Tendsto (share (combined (towerFailure s))) atTop (𝓝 (1-survival s fullMass+residual s fullMass)) := by
  let V := fun r => residual s (fun l => truncMass l (r+1))
  have bounded (r : ℕ) : Tendsto (share (additional (boundedFailure s (r+1)))) atTop (𝓝 (V r)) :=
    bounded_additional pit s odd h5 h11 r
  have tail := (truncations_tendsto_of_pit pit s).comp (tendsto_add_atTop_nat 1)
  have lower : Tendsto (fun r => V r-(towerDensity s-finiteDensity s (r+1))) atTop (𝓝 (residual s fullMass)) := by
    simpa only [Function.comp_apply,sub_self,sub_zero] using
      (residual_limit s).sub ((tendsto_const_nhds (x:=towerDensity s)).sub tail)
  have extra : Tendsto (share (additional (towerFailure s))) atTop (𝓝 (residual s fullMass)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨r,hr⟩ := (lower.eventually_const_lt ha).exists
      filter_upwards [((bounded r).sub (tower.sub (finite_density_of_pit s (r+1) pit))).eventually_const_lt hr] with X hX
      exact hX.trans_le (sub_le_iff_le_add.mpr (transfer s (r+1) X).2)
    · intro b hb
      obtain ⟨r,hr⟩ := ((residual_limit s).eventually_lt_const hb).exists
      filter_upwards [(bounded r).eventually_lt_const hr] with X hX
      exact (transfer s (r+1) X).1.trans_lt hX
  exact ((tower_share pit s odd tower).add extra).congr (fun X => (separate _ X).symm)

#print axioms bounded_combined
#print axioms tower_combined
end
end Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
