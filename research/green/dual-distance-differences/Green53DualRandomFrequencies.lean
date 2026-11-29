import Green53RandomMedianCounts
import Green53DualTypicalDirections

/-! # Typical tuples and typical shifts with exponentially small exceptional fractions -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53BasisHoles
open scoped Classical

theorem rare_frequencies (K:ℕ) {ε:ℝ} (ep:0<ε) : ∃ ρ:ℝ,0<ρ ∧ ∀ᶠ n in atTop,
    (univ.filter (fun b:Fin K→Frame n=>2*K*Real.exp (-ρ*n)<((atypical_frequency b ε).card:ℝ)/(2:ℝ)^n)).card*
      2^(n/4-1)≤Fintype.card (Fin K→Frame n) := by
  obtain ⟨ρ,rp,d,N,h⟩ := frequency_test (Fin K) ep
  refine ⟨ρ,rp,?_⟩
  have q := exceptional_test K (fun n b=>((atypical_frequency b ε).card:ℝ)/(2:ℝ)^n≤
    2*(K:ℝ)*Real.exp (-ρ*n)) d N (by simpa using h)
  simpa only [not_le] using q

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.rare_frequencies
