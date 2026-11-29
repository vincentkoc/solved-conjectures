import Erdos478MovingSpanEnvelope

/-! Unweighted mean over the rational primes, with a maximum over both length and location. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology
noncomputable section

def cutoffCost (X B : ℕ) : ℝ := (sqrt (X:ℝ)+1)/X.primeCounting+4/radius X+
  (16+2304/log 2)*(B/scale X)

theorem mean_at_cutoff : ∀ᶠ X : ℕ in atTop,∀ B : ℕ,0<B → B≤X → ∀ b : ℕ→ℕ,
    (∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → b p≤B) →
    primeMean X (fun p => maximalLoss p (b p))≤cutoffCost X B := by
  filter_upwards [radius_grows.eventually_ge_atTop 1,chebyshev_denominator,eventually_ge_atTop 3] with X rad pr hx
  intro B bp bx b limit
  have x : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have c : 0<log 2/2 := by positivity
  have raw := calibrated_mean (by omega : 2≤X) bp rad c pr (radius_usable hx bx) b limit
  apply raw.trans_eq
  rw [radius_square x,cutoffCost];ring

theorem mean_critical {b : ℕ→ℕ} (short : Tendsto (fun p : ℕ => (b p:ℝ)/scale p) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => maximalLoss p (b p))) atTop (𝓝 0) := by
  have shrink : Tendsto (fun X : ℕ => 4/radius X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop radius_grows
  have lim := (small_prime_mass.add shrink).add ((cap_negligible short).const_mul (16+2304/log 2))
  simp only [mul_zero,add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun _ => mean_nonneg (fun p _ => maximal_nonneg p _)
  · filter_upwards [mean_at_cutoff,eventually_ge_atTop 1] with X estimate large
    have step := estimate (cap b X) (cap_pos b X) (cap_le large b) (fun p => min (b p) p)
      (fun _ hp hh => trunc_le_cap b hp hh)
    simpa only [maximal_trunc,cutoffCost] using step

#print axioms cutoffCost
#print axioms mean_at_cutoff
#print axioms mean_critical
end
end Erdos478.MaximalWindows