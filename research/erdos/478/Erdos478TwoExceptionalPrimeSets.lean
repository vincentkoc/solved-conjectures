import Erdos478AffineBoxDensity

/-! A reusable density-one criterion for a property that fails only for a
rare band event or a rare prime-divisor event, up to finitely many primes. -/
namespace Erdos478.DoublingErasures
open Finset Filter Topology Real PrimeSpacing GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

private theorem event_cover (A : PrimeAverage) (P Q R : ℕ → Prop) {ε : ℝ} (ep : 0<ε)
    (cover : ∀ᶠ p : ℕ in atTop,p.Prime → P p → Q p ∨ R p) :
    ∀ᶠ X : ℕ in atTop,A.avg X (primeEvent P)<A.avg X (primeEvent Q)+A.avg X (primeEvent R)+ε := by
  obtain ⟨B,imp⟩ := eventually_atTop.mp cover
  let tail := fun p => if B<p then primeEvent P p else 0
  have change := A.finite_change (a:=primeEvent P) (b:=tail) B (fun p h _ => by simp [tail,h])
  filter_upwards [change.eventually_lt_const ep] with X small
  have le := A.mono X (a:=tail) (b:=primeEvent Q+primeEvent R) (by
    intro p pr
    have yes : B<p → P p → Q p ∨ R p := fun big => imp p big.le pr
    by_cases big : B<p <;> by_cases hp : P p <;> by_cases hq : Q p <;> by_cases hr : R p <;>
      simp [tail,big,primeEvent,hp,hq,hr,Pi.add_apply]
    simp_all)
  rw [map_add] at le
  change A.avg X (primeEvent P)-A.avg X tail<ε at small
  linarith only [le,small]

theorem dense_of_two_exceptions (pit : DegreeOnePrimeIdealTheorem) (P : ℕ → Prop)
    (rare : ∀ ε : ℝ,0<ε → ∃ Q R : ℕ → Prop,(∀ᶠ p : ℕ in atTop,p.Prime → ¬P p → Q p ∨ R p) ∧
      (∀ᶠ X : ℕ in atTop,primeFraction X Q<ε) ∧ (∀ᶠ X : ℕ in atTop,primeFraction X R<ε)) :
    Tendsto (fun X => primeFraction X P) atTop (𝓝 1) := by
  let A := countingAverage pit
  have eq (T : ℕ → Prop) : ∀ X,A.avg X (primeEvent T)=primeFraction X T := fun X => ordinary_event X T
  have zero : Tendsto (fun X => primeFraction X (fun p => ¬P p)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a neg
      exact Eventually.of_forall (fun X => neg.trans_le (by unfold primeFraction;positivity))
    · intro ε ep
      have third : 0<ε/3 := by positivity
      obtain ⟨Q,R,cover,first,second⟩ := rare (ε/3) third
      filter_upwards [event_cover A _ _ _ third cover,first,second] with X total left right
      rw [eq,eq,eq] at total
      linarith only [total,left,right]
  have limit := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
  rw [sub_zero] at limit
  exact limit.congr' ((fraction_complement P).mono fun X same => by dsimp;linarith)

#print axioms dense_of_two_exceptions
end
end Erdos478.DoublingErasures
