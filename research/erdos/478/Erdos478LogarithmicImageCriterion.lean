import Erdos478FixedAccuracySampleCounts
import FormalConjectures.ErdosProblems.«478»

/-! The literal factorial-image limit is equivalent to convergence in probability
of the log-scale readout at every eligible Bernoulli retention schedule. -/
namespace Erdos478.BinomialReadout
open Filter Finset ThinnedImages
open scoped Classical Topology

def observedLimit (L : Filter ℕ) (s : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∀ η : ℝ,0<η → ∀ᶠ p in L,probability s p (fun J ↦ ε≤|normalized s p J-c|)<η

theorem calibrated_error {L : Filter ℕ} (base : L ≤ atTop) {s : ℕ → ℝ}
    (bounds : ∀ᶠ p in L,0 ≤ s p ∧ s p≤1/2) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p in L,probability s p (fun J ↦ ε≤|normalized s p J-target p|)<η := by
  filter_upwards [calibrated base bounds signal ep et,bounds] with p h hr
  exact (chance_mono _ hr.1 (by linarith [hr.2]) (fun J _ bad ↦ Or.inl bad)).trans_lt h

theorem sparse_reads {L : Filter ℕ} (base : L ≤ atTop) {s : ℕ → ℝ}
    (bounds : ∀ᶠ p in L,0 ≤ s p ∧ s p≤1/2) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    (vanishes : Tendsto s L (𝓝 0)) {ε η : ℝ} (ep : 0<ε) (et : 0<η) :
    ∀ᶠ p in L,probability s p (fun J ↦ ε≤(J.card:ℝ)/p)<η := by
  filter_upwards [calibrated base bounds signal ep et,bounds,vanishes.eventually_lt_const (half_pos ep)] with p h hr small
  exact (chance_mono _ hr.1 (by linarith [hr.2]) (fun J _ bad ↦ Or.inr ((show 2*s p≤ε by linarith).trans bad))).trans_lt h

theorem calibrated_iff {L : Filter ℕ} (base : L ≤ atTop) {s : ℕ → ℝ}
    (bounds : ∀ᶠ p in L,0 ≤ s p ∧ s p≤1/2) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop) (c : ℝ) :
    Tendsto target L (𝓝 c) ↔ observedLimit L s c := by
  constructor
  · intro ends ε ep η et
    have near := (Metric.tendsto_nhds.mp ends) (ε/2) (half_pos ep)
    filter_upwards [near,calibrated_error base bounds signal (half_pos ep) et,bounds] with p close small hr
    apply (chance_mono _ hr.1 (by linarith [hr.2]) ?_).trans_lt small
    intro J _ fail
    rw [Real.dist_eq] at close
    have tri := abs_sub_le (normalized s p J) (target p) c
    linarith
  intro observed
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have a := observed (ε/2) (half_pos ep) (1/3) (by norm_num)
  have b := calibrated_error base bounds signal (half_pos ep) (by norm_num : (0:ℝ)<1/3)
  filter_upwards [a,b,bounds] with p near acc hr
  let A (J : Finset ℕ) := ε/2≤|normalized s p J-c|
  let B (J : Finset ℕ) := ε/2≤|normalized s p J-target p|
  have bound := chance_or (window p) hr.1 (by linarith [hr.2]) A B
  have prob : probability s p A+probability s p B<1 := by
    change probability s p A<1/3 at near
    change probability s p B<1/3 at acc
    linarith
  obtain ⟨J,_,ok⟩ := exists_outside _ _ _ (bound.trans_lt prob)
  have good := not_or.mp ok
  have v := lt_of_not_ge good.1
  have w := lt_of_not_ge good.2
  change |normalized s p J-c|<ε/2 at v
  change |normalized s p J-target p|<ε/2 at w
  rw [Real.dist_eq]
  have tri := abs_sub_le (target p) (normalized s p J) c
  rw [abs_sub_comm (target p) (normalized s p J)] at tri
  linarith

theorem prime_log_rate_iff (s : ℕ → ℝ) (c : ℝ)
    (bounds : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime},0 ≤ s p ∧ s p≤1/2)
    (signal : Tendsto (fun p : ℕ ↦ s p*Real.log p) (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) atTop) :
    Tendsto (fun p : ℕ ↦ (((Ico 1 p).image (fun i ↦ i.factorial%p)).card:ℝ)/p)
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c) ↔ observedLimit (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) s c :=
  calibrated_iff inf_le_left bounds signal c

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.observedLimit
#print axioms Erdos478.BinomialReadout.calibrated_error
#print axioms Erdos478.BinomialReadout.sparse_reads
#print axioms Erdos478.BinomialReadout.calibrated_iff
#print axioms Erdos478.BinomialReadout.prime_log_rate_iff
