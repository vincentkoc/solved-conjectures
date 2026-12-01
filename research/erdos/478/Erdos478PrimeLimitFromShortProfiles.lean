import Erdos478FiniteProfileDecoder
import FormalConjectures.ErdosProblems.«478»

/-! Exact replacement of the image statistic in the original prime
filter, using only its subcube-root initial observation vector. -/
namespace Erdos478.ProfileRecovery
open Filter Finset
open scoped Topology

theorem prime_limit_equivalence (c : ℝ) :
    Tendsto (fun p : ℕ ↦ (((Ico 1 p).image (fun i ↦ i.factorial%p)).card:ℝ)/p)
        (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c) ↔
      Tendsto (fun p : ℕ ↦ (decodedImageSize p (observedProfile p):ℝ)/p)
        (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c) := by
  apply tendsto_congr'
  have primes : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime},p.Prime :=
    (show ∀ᶠ p : ℕ in Filter.principal {p : ℕ | p.Prime},p.Prime by simp).filter_mono inf_le_right
  filter_upwards [primes] with p hp
  rw [exact_image_size hp]

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.prime_limit_equivalence
