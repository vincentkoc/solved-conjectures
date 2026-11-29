import Erdos478CriticalErasureQuantiles
import Erdos478QuantitativeGapSampleTail
import Erdos478MovingErasureSurvival
import Erdos478HalfCreditAverage

/-! Positive critical-width quantiles for an adversarial erasure in either half. -/
namespace Erdos478.CriticalErasures
open Finset Filter Topology PrimeSpacing GapDensity HalfDeficitDensity EvenGapBlocks RootMoments
open scoped Classical
noncomputable section

private theorem event_union (A : PrimeAverage) (P Q R : ℕ → Prop) {ε : ℝ} (pos : 0<ε)
    (cover : ∀ᶠ p : ℕ in atTop, p.Prime → P p → Q p ∨ R p) :
    ∀ᶠ X : ℕ in atTop, A.avg X (primeEvent P) < A.avg X (primeEvent Q)+A.avg X (primeEvent R)+ε := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp cover
  let tail := fun p => if B<p then primeEvent P p else 0
  have cut := A.finite_change (a:=primeEvent P) (b:=tail) B (fun p hp _ => by simp [tail,hp])
  filter_upwards [cut.eventually_lt_const pos] with X diff
  have mono := A.mono X (a:=tail) (b:=primeEvent Q+primeEvent R) (by
    intro p pr
    have h : B<p → P p → Q p ∨ R p := fun big => hB p big.le pr
    by_cases big : B<p <;> by_cases hp : P p <;> by_cases hq : Q p <;> by_cases hr : R p <;>
      simp [tail,big,primeEvent,hp,hq,hr,Pi.add_apply]
    simp_all)
  rw [map_add] at mono
  change A.avg X (primeEvent P)-A.avg X tail<ε at diff
  linarith

theorem critical_width_quantile (pit : DegreeOnePrimeIdealTheorem) (b D : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ᶠ X : ℕ in atTop,
      primeFraction X (fun p => ¬survives b D p (width δ p))<ε := by
  let A := countingAverage pit
  let L := 2*((D+b:ℕ):ℝ)
  have pos : 0<ε/3 := by positivity
  obtain ⟨n,lo⟩ := small_sample_fraction A (L:=L) pos
  obtain ⟨K,good⟩ := good_of_sample n b D
  obtain ⟨δ,dp,du,cl⟩ := cluster_quantile K pos
  let P := fun p => ¬survives b D p (width δ p)
  let Q := fun p => totalSample n p≤L
  have cover : ∀ᶠ p : ℕ in atTop, p.Prime → P p → Q p ∨ clumped K δ p := by
    filter_upwards [good] with p good pr bad
    by_cases low : Q p
    · exact Or.inl low
    · exact Or.inr (by by_contra no;exact bad (good pr _ no (lt_of_not_ge low)))
  refine ⟨δ,dp,du,?_⟩
  filter_upwards [event_union A _ _ _ pos cover,lo,cl] with X union few short
  have e (T : ℕ → Prop) : A.avg X (primeEvent T)=primeFraction X T := ordinary_event X T
  change A.avg X (primeEvent Q)<ε/3 at few
  rw [e] at few
  rw [e,e,e] at union
  change primeFraction X P<ε
  linarith only [union,few,short]

#print axioms critical_width_quantile
end
end Erdos478.CriticalErasures
