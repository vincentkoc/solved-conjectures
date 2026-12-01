import Erdos478LogarithmicImageCriterion

/-! An explicit vanishing retention schedule: log log p / log p.
The expectation of the read count is exactly its rate times p−1. -/
namespace Erdos478.BinomialReadout
open Filter Finset ThinnedImages SampledRepeats
open scoped Classical Topology

noncomputable def iteratedRate (p : ℕ) := Real.log (Real.log p)/Real.log p

theorem log_modulus_grows : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem iterated_rate_vanishes : Tendsto iteratedRate atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_modulus_grows

theorem iterated_range : ∀ᶠ p in atTop,0 ≤ iteratedRate p ∧ iteratedRate p ≤ 1/2 := by
  filter_upwards [log_modulus_grows.eventually_ge_atTop 1,iterated_rate_vanishes.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with p h small
  exact ⟨div_nonneg (Real.log_nonneg h) (by linarith),small.le⟩

theorem iterated_signal : Tendsto (fun p ↦ iteratedRate p*Real.log p) atTop atTop := by
  apply (Real.tendsto_log_atTop.comp log_modulus_grows).congr'
  filter_upwards [log_modulus_grows.eventually_gt_atTop 0] with p pos
  exact (div_mul_cancel₀ _ pos.ne').symm

theorem iterated_expected_reads (p : ℕ) :
    weighted (Ico 1 p) (iteratedRate p) (fun J ↦ (J.card:ℝ))=(p-1:ℕ)*iteratedRate p := by
  rw [mean_size,Nat.card_Ico]

theorem iterated_prime_iff (c : ℝ) :
    Tendsto (fun p : ℕ ↦ (((Ico 1 p).image (fun i ↦ i.factorial%p)).card:ℝ)/p)
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c) ↔
      observedLimit (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) iteratedRate c :=
  prime_log_rate_iff iteratedRate c (iterated_range.filter_mono inf_le_left) (iterated_signal.mono_left inf_le_left)

theorem iterated_sparse_reads {ε η : ℝ} (ep : 0 < ε) (et : 0 < η) : ∀ᶠ p in atTop,
    probability iteratedRate p (fun J ↦ ε ≤ (J.card:ℝ)/p) < η :=
  sparse_reads le_rfl iterated_range iterated_signal iterated_rate_vanishes ep et

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.iteratedRate
#print axioms Erdos478.BinomialReadout.log_modulus_grows
#print axioms Erdos478.BinomialReadout.iterated_rate_vanishes
#print axioms Erdos478.BinomialReadout.iterated_range
#print axioms Erdos478.BinomialReadout.iterated_signal
#print axioms Erdos478.BinomialReadout.iterated_expected_reads
#print axioms Erdos478.BinomialReadout.iterated_prime_iff
#print axioms Erdos478.BinomialReadout.iterated_sparse_reads
