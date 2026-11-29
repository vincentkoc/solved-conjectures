import ThetaHardyBandReciprocals
import ThetaHardyBandDensity
import ThetaHardyWideningTests

/-! One unbounded band retains the leading original sum and controls both sign masses outside a single exception set. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyWideningBand
open ThetaPrimeDensity ThetaPrimeProgressions ThetaHardyWideningTests
open ThetaHardyBandDiagonal

theorem select (r : ℕ → ℝ) (pace : Tendsto r atTop atTop) :
    ∃ w : ℕ → ℕ,Monotone w ∧ Tendsto w atTop atTop ∧ ∃ E : ℕ → Prop,
      Summable (primeRecip E) ∧
      (∀ X : ℕ,2≤X → ((primeSet E X).card:ℝ)≤X/(log X*√(log X))) ∧
      Tendsto (fun X : ℕ => ((primeSet E X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) ∧
      ∀ᶠ p : ℕ in atTop,upper (w p)≤r p ∧ upper (w p)≤log p ∧ (¬E p → good (w p) p) := by
  classical
  let P k n := ¬good k n
  have Pthin (k : ℕ) := ThetaHardyWideningTests.test k
  choose C pos bound using Pthin
  have sums (k : ℕ) : Summable (primeRecip (P k)) := summable_primeRecip_of_count _ ⟨C k,pos k,bound k⟩
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have floors (k : ℕ) : ∃ m : ℕ,∀ n : ℕ,m≤n → upper k≤r n ∧ upper k≤log n :=
    eventually_atTop.mp ((pace.eventually_ge_atTop (upper k)).and (hlog.eventually_ge_atTop (upper k)))
  choose floor slow using floors
  obtain ⟨N,Nge,all⟩ := ThetaHardyBandReciprocals.schedule P sums floor
  let w := stage C ThetaHardyBandDensity.budget N
  let E := diagonal w P
  have grow : Tendsto w atTop atTop := grows C N ThetaHardyBandDensity.grows
  have reciprocal : Summable (primeRecip E) := all w (fun _ z => (valid z).2)
  have full : ∀ X : ℕ,2≤X → ((primeSet E X).card:ℝ)≤X/(log X*√(log X)) :=
    ThetaHardyBandDensity.count (exceptions N ThetaHardyBandDensity.monotone (fun _ => sqrt_nonneg _) bound)
  refine ⟨w,increasing C N ThetaHardyBandDensity.monotone,grow,E,reciprocal,full,ThetaHardyBandDensity.density full,?_⟩
  filter_upwards [grow.eventually_gt_atTop 0] with p nz
  have act := (valid nz.ne').2
  obtain ⟨v,l⟩ := slow (w p) p ((Nge _).trans act)
  exact ⟨v,l,fun free => by by_contra h;exact free ⟨nz.ne',h⟩⟩

end Arxiv.«2501.03234».ThetaHardyWideningBand
#print axioms Arxiv.«2501.03234».ThetaHardyWideningBand.select
