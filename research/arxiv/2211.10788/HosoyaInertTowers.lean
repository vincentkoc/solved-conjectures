import HosoyaInertTruncations
import HosoyaOddQuadraticTowers

/-! Ordinary prime counts on the inert coset at finite and infinite odd tower depth. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Finset Filter Topology PrimaryObstructions Erdos478 Erdos478.RootMoments QuadraticCRT
open scoped Classical
noncomputable section

def sifted (P : ℕ → Prop) (p : ℕ) := primeGate p ∧ ¬P p


private theorem indicator (P : ℕ → Prop) (X : ℕ) :
    share P X=(∑ p ∈ X.primesLE,if P p then (1:ℝ) else 0)/X.primeCounting := by
  rw [←sum_filter]; simp [share]

private theorem transfer (s : Finset Nat.Primes) (r X : ℕ) :
    share (sifted (towerFailure s)) X ≤ share (sifted (boundedFailure s r)) X ∧
    share (sifted (boundedFailure s r)) X ≤ share (sifted (towerFailure s)) X +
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
    simp [sifted,short,long]
  · by_cases long : towerFailure s p <;> by_cases e : primeGate p <;> norm_num [sifted,short,long,e]

theorem finiteMass_limit (s : Finset Nat.Primes) :
    Tendsto (fun r => finiteMass s (fun l => truncMass l (r+1))) atTop (𝓝 (finiteMass s fullMass)) := by
  have loc (l : Nat.Primes) := (truncMass_tendsto l.property).comp (tendsto_add_atTop_nat 1)
  have factor (l : Nat.Primes) : Tendsto (fun r => localValue (fun k => truncMass k (r+1)) l) atTop (𝓝 (localValue fullMass l)) := by
    unfold localValue
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (loc l))
    · exact tendsto_const_nhds.sub (loc l)
  exact (tendsto_finsetProd s (fun l _ => factor l)).div_const 8

theorem bounded_share_inert (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) :
    Tendsto (share (sifted (boundedFailure s (r+1)))) atTop (𝓝 (finiteMass s (fun l => truncMass l (r+1)))) := by
  apply share_of_mean
  let P := sifted (boundedFailure s (r+1))
  have eq : (fun p => if P p then (1:ℝ) else 0)=
      (fun p => if primeGate p ∧ ¬boundedFailure s (r+1) p then 1 else 0) := by
    funext p
    by_cases h : primeGate p ∧ ¬boundedFailure s (r+1) p <;> simp [P,sifted,h]
  rw [eq]
  exact bounded_mean (GapDensity.countingAverage pit) s odd h5 h11 r

theorem tower_share_inert (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odd : ∀ l∈s, Odd l.val) (h5 : five∈s) (h11 : eleven∈s)
    (tower : Tendsto (share (towerFailure s)) atTop (𝓝 (towerDensity s))) :
    Tendsto (share (sifted (towerFailure s))) atTop (𝓝 (finiteMass s fullMass)) := by
  let V := fun r => finiteMass s (fun l => truncMass l (r+1))
  have bounded (r : ℕ) : Tendsto (share (sifted (boundedFailure s (r+1)))) atTop (𝓝 (V r)) :=
    bounded_share_inert pit s odd h5 h11 r
  have tail := (truncations_tendsto_of_pit pit s).comp (tendsto_add_atTop_nat 1)
  have lower : Tendsto (fun r => V r-(towerDensity s-finiteDensity s (r+1))) atTop (𝓝 (finiteMass s fullMass)) := by
    simpa only [Function.comp_apply,sub_self,sub_zero] using
      (finiteMass_limit s).sub ((tendsto_const_nhds (x:=towerDensity s)).sub tail)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := (lower.eventually_const_lt ha).exists
    filter_upwards [((bounded r).sub (tower.sub (finite_density_of_pit s (r+1) pit))).eventually_const_lt hr] with X hX
    exact hX.trans_le (sub_le_iff_le_add.mpr (transfer s (r+1) X).2)
  · intro b hb
    obtain ⟨r,hr⟩ := ((finiteMass_limit s).eventually_lt_const hb).exists
    filter_upwards [(bounded r).eventually_lt_const hr] with X hX
    exact (transfer s (r+1) X).1.trans_lt hX

#print axioms bounded_share_inert
#print axioms tower_share_inert
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
