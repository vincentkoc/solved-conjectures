import ThetaHardyPowerHeightSplit
import ThetaHardyCentralBand

/-! Uniform prime exceptions over a compact interval of multipliers of the power height. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightUniform
open ThetaHardyPowerHeightSplit ThetaHardyPrimeExceptionFilter ThetaPrimeDensity ThetaPrimeProgressions

def exceptional (a b α ε : ℝ) (p : ℕ) := ∃ t∈Set.Icc a b,
    ε≤|upper p α t/((p:ℝ)*log p)-(1-α)/2| ∨ ε≤|lower p α t/((p:ℝ)*log p)-α/2|

theorem original {a b α ε : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤α) (one : α≤1) (he : 0<ε) :
    thin (exceptional a b α ε) := by
  classical
  let P := exceptional a b α ε
  let t (p : ℕ) := if h : P p then Classical.choose h else a
  have range (p) : t p∈Set.Icc a b := by
    by_cases h : P p
    · simpa only [t,dif_pos h] using (Classical.choose_spec h).1
    · simp only [t,dif_neg h,Set.mem_Icc,le_refl,true_and,ab]
  have H := Metric.tendsto_nhds.mp (curve ha ab half one range) ε he
  have L := Metric.tendsto_nhds.mp (complement ha ab half one range) ε he
  have good : ∀ᶠ p : ℕ in primes,¬P p := by
    filter_upwards [H,L] with p up lo
    intro h
    simp only [Real.dist_eq,t,dif_pos h] at up lo
    rcases (Classical.choose_spec h).2 with u|v
    · exact (not_le.mpr up) u
    · exact (not_le.mpr lo) v
  exact mono (show thin (fun p => ¬¬P p) from good) (fun _ _ h => not_not_intro h)

theorem primes_outside {a b α ε : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤α) (one : α≤1) (he : 0<ε) :
    Tendsto (fun X : ℕ => ((primeSet (exceptional a b α ε) X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) ∧
    Summable (primeRecip (exceptional a b α ε)) ∧
    ∀ (q : ℕ) [NeZero q] (r : ZMod q),IsUnit r →
      ¬Summable (primeRecip (fun p => (p:ZMod q)=r ∧ ¬exceptional a b α ε p)) := by
  have e := original ha ab half one he
  have sum := summable_primeRecip_of_count _ e
  exact ⟨density e,sum,fun _ _ _ hr => ThetaHardyCentralBand.progression sum hr⟩

end Arxiv.«2501.03234».ThetaHardyPowerHeightUniform
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightUniform.original
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightUniform.primes_outside
