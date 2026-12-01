import Erdos478ObservableHistogramResolution
import Erdos478IteratedLogFactorialReads

/-! A single sparse mask estimates the full distribution of factorial
multiplicities, including absent residues, with vanishing normalized ℓ¹ error. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Classical Topology

noncomputable def calibratedLoss (s : ℕ → ℝ) (p : ℕ) :=
  let a := settings (selected s p)
  factorialLoss s a.1 a.2.1 p

theorem calibrated_histogram {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤ s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p in L,probability s p (fun J ↦ ε≤calibratedLoss s p J)<η := by
  have small := resolution_zero.comp (selected_grows base s bounds signal)
  filter_upwards [selected_usable base s bounds signal,bounds,(eventually_ge_atTop 2).filter_mono base,
    small.eventually_lt_const ep,small.eventually_lt_const et] with p eligible rates hp tiny rare
  let l := selected s p
  have chosen := settings_spec l
  obtain ⟨fits,fails⟩ := eligible
  have positive : 0<accuracy s p := chosen.2.1.trans_le fits
  have half : s p≤1/2 := by linarith [rates.2]
  have ok := accuracy_fits rates.1 half positive
  have bound := finite_factorial_risk hp s (settings l).1 chosen.1 positive ok.1 ok.2 rates.2
  apply (chance_mono (window p) rates.1 (by linarith [rates.2] : s p≤1) ?_).trans_lt (bound.trans_lt (fails.trans_lt rare))
  intro J _ bad
  exact ((chosen.2.2 _ fits).trans tiny).trans_le bad

theorem iterated_histogram {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p : ℕ in atTop,
    probability iteratedRate p (fun J ↦ ε≤calibratedLoss iteratedRate p J ∨ ε≤(J.card:ℝ)/p)<η := by
  have bounds : ∀ᶠ p in atTop,0≤ iteratedRate p ∧ iteratedRate p≤1/4 := by
    filter_upwards [iterated_range,iterated_rate_vanishes.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with p both h
    exact ⟨both.1,h.le⟩
  have h := calibrated_histogram le_rfl iteratedRate bounds iterated_signal ep (half_pos et)
  have count := iterated_sparse_reads ep (half_pos et)
  filter_upwards [bounds,h,count] with p r hist card
  have su : iteratedRate p≤1 := by linarith [r.2]
  unfold probability at hist card
  exact (chance_or (window p) r.1 su _ _).trans_lt (by linarith only [hist,card])

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.calibratedLoss
#print axioms Erdos478.MultiplicitySamples.calibrated_histogram
#print axioms Erdos478.MultiplicitySamples.iterated_histogram
