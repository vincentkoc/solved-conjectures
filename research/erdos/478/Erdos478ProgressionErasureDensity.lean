import Erdos478ProgressionObstructionDensity
import Erdos478ProgressionErasureSurvival
import Erdos478SubcriticalErasureDensity

/-! Transfer the finite collision certificate and the analytic prime average
to prime-dependent widths in arbitrary modular directions. -/
namespace Erdos478.ProgressionErasures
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

theorem critical_quantile (pit : DegreeOnePrimeIdealTheorem) (b D : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧ ∀ᶠ X : ℕ in atTop,
      primeFraction X (fun p => ¬survives b D p (apWidth δ p))<ε := by
  let A := countingAverage pit
  have third : 0<ε/3 := by positivity
  obtain ⟨S,sz,bands,rare⟩ := frequent_bands A (D+2*b) 0 third
  let F := commonForm (bandCap S)
  obtain ⟨δ,dp,du,thin⟩ := obstruction_quantile (common_restricted (bandCap S)) third
  let P := fun p => ¬survives b D p (apWidth δ p)
  let Q := fun p => ¬Active S p
  let R := fun p => Obstructed F p (apWidth δ p)
  have cover : ∀ᶠ p : ℕ in atTop,p.Prime → P p → Q p ∨ R p := by
    filter_upwards [survival_from_bands S bands (b:=b) (D:=D) sz.ge] with p yes pr bad
    by_contra! h
    exact bad (yes pr (Classical.not_not.mp h.1) _ h.2)
  refine ⟨δ,dp,du,?_⟩
  filter_upwards [event_cover A P Q R third cover,rare,thin] with X all small short
  have eq (T : ℕ → Prop) : A.avg X (primeEvent T)=primeFraction X T := ordinary_event X T
  change A.avg X (primeEvent Q)<ε/3 at small
  rw [eq] at small
  rw [eq,eq,eq] at all
  change primeFraction X R<ε/3 at short
  change primeFraction X P<ε
  linarith only [all,small,short]

theorem subcritical_density (pit : DegreeOnePrimeIdealTheorem) (H : ℕ → ℕ)
    (thin : CriticalErasures.Subcritical (fun p => (H p)^2)) (b D : ℕ) :
    Tendsto (fun X => primeFraction X (fun p => survives b D p (H p))) atTop (𝓝 1) := by
  let A := countingAverage pit
  let P := fun p => ¬survives b D p (H p)
  have zero : Tendsto (fun X => primeFraction X P) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a neg
      exact Eventually.of_forall (fun X => neg.trans_le (by unfold primeFraction;positivity))
    · intro ε ep
      have third : 0<ε/3 := by positivity
      obtain ⟨δ,dp,_,cut⟩ := critical_quantile pit b D third
      let Q := fun p => ¬survives b D p (apWidth δ p)
      let R := fun p : ℕ => δ*p<(((H p)^2:ℕ):ℝ)*log p
      have cover (p : ℕ) (pr : p.Prime) (bad : P p) : Q p ∨ R p := by
        by_cases big : R p
        · exact Or.inr big
        · left
          intro good
          apply bad (survives_mono (H:=apWidth δ p) ?_ good)
          apply Nat.le_sqrt'.mpr
          apply Nat.le_floor
          exact (le_div_iff₀ (log_pos (Nat.one_lt_cast.mpr pr.one_lt))).mpr (le_of_not_gt big)
      filter_upwards [cut,(thin δ dp).eventually_lt_const third,
        event_cover A P Q R third (Eventually.of_forall cover)] with X first second combined
      have eq (T : ℕ → Prop) : A.avg X (primeEvent T)=primeFraction X T := ordinary_event X T
      rw [eq,eq,eq] at combined
      change primeFraction X Q<ε/3 at first
      change primeFraction X R<ε/3 at second
      linarith only [first,second,combined]
  have one := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
  rw [sub_zero] at one
  exact one.congr' ((fraction_complement (fun p => survives b D p (H p))).mono fun _ eq => by
    dsimp [P];linarith)

#print axioms critical_quantile
#print axioms subcritical_density
end
end Erdos478.ProgressionErasures
