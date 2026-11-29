import Erdos478ForecastDeficitCertificate

/-! # Unbounded forecast errors up to a prime-dependent factorial gap cutoff -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap GapSieve GapDensity BandWeights FirstCollision FrobeniusCounts
open scoped Classical
noncomputable section

theorem errors_mono {s t : Finset ℕ} (sub : s⊆t) (P : Forecast) (x : ℕ → ℕ) :
    errors s P x≤errors t P x := card_le_card (filter_subset_filter _ sub)

theorem eligible_mono : Monotone eligible := by
  intro a b h l hl
  obtain ⟨p,r,lo,hi⟩ := eligible_mem.mp hl
  exact eligible_mem.mpr ⟨p,r,lo,hi.trans h⟩

/-- The cutoff may depend on the prime modulus. Relative-prime-density escape
from every bounded prefix suffices. The empirical estimate remains uniform in
the entire forecast, including a choice made after the prime cutoff. -/
theorem moving_errors (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    (H : ℕ → ℕ) (escape : ∀ K, Tendsto (fun X => fraction X (fun p => H p<K)) atTop (𝓝 0))
    (M : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Forecast, fraction X (fun p => primeErrors (eligible (H p)) P p≤M)<ε := by
  let b : ℝ := 1/6
  let A := errorExponent b/2
  have bp : 0<b := by norm_num [b]
  have hi : b<1/3 := by norm_num [b]
  have ap := errorExponent_pos bp hi
  have pos : 0<A := half_pos ap
  have rate := below_third pit input bp hi (show A<errorExponent b from half_lt_self ap)
  have grow := tendsto_nat_floor_atTop.comp (loglog_grows.const_mul_atTop bp)
  have small : Tendsto (fun J : ℕ => exp (-A*log (log J))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    simpa only [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp (loglog_grows.const_mul_atTop pos)
  obtain ⟨K,⟨r,large⟩,tiny⟩ := ((rate.and (grow.eventually_ge_atTop M)).and
    (small.eventually_lt_const (half_pos hε))).exists
  filter_upwards [r,(escape K).eventually_lt_const (half_pos hε)] with X rx short
  intro P
  have cover := fraction_cover X (fun p => primeErrors (eligible (H p)) P p≤M)
    (fun p => primeErrors (eligible K) P p≤⌊b*log (log K)⌋₊) (fun p => H p<K) (by
      intro p _ h
      rcases lt_or_ge (H p) K with less|ge
      · exact Or.inr less
      · exact Or.inl ((errors_mono (eligible_mono ge) P _).trans (h.trans large)))
  linarith only [cover,rx P,short,tiny]

theorem escape_of_growth (pit : DegreeOnePrimeIdealTheorem) (H : ℕ → ℕ)
    (grow : ∀ K : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → K≤H p) (K : ℕ) :
    Tendsto (fun X => fraction X (fun p => H p<K)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (grow K)
  have zero : density ∅ (fun _ => False)=0 := by simp [density,uniform]
  rw [← zero]
  apply density_limit pit _ (by simp) _ _ B
  intro p hp pr
  simp [(hB p hp.le pr).not_gt]

/-- As the prime cutoff grows, errors and missing nonzero residues exceed any
two prescribed thresholds on a fraction tending to one, uniformly in forecasts. -/
theorem moving_deficit (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    (H : ℕ → ℕ) (escape : ∀ K, Tendsto (fun X => fraction X (fun p => H p<K)) atTop (𝓝 0))
    (M D : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Forecast, 1-ε<fraction X (fun p =>
      M<primeErrors (eligible (H p)) P p ∧ ((Ico 1 p).image (fun i => i.factorial%p)).card+D≤p-1) := by
  let good (p : ℕ) := D+1≤MeanDeficit.deficit p
  have prob : Tendsto (fun X => fraction X good) atTop (𝓝 1) := by
    have h := natural_density_of_prime_ideal_theorem pit (D+1)
    apply h.congr
    intro X
    apply congrArg (fun u : Finset ℕ => (u.card:ℝ)/(Nat.primesLE X).card)
    ext p
    simp [good]
  filter_upwards [moving_errors pit input H escape M (half_pos hε),prob.eventually_const_lt
    (show 1-ε/2<1 by linarith)] with X err mass
  intro P
  let pass (p : ℕ) := M<primeErrors (eligible (H p)) P p ∧
    ((Ico 1 p).image (fun i => i.factorial%p)).card+D≤p-1
  have cover := fraction_cover X good pass (fun p => primeErrors (eligible (H p)) P p≤M) (by
    intro p _ hg
    rcases lt_or_ge M (primeErrors (eligible (H p)) P p) with lt|ge
    · change D+1≤p-((Ico 1 p).image (fun i => i.factorial%p)).card at hg
      exact Or.inl ⟨lt,by omega⟩
    · exact Or.inr ge)
  change 1-ε<fraction X pass
  linarith only [cover,err P,mass]

#print axioms errors_mono
#print axioms eligible_mono
#print axioms moving_errors
#print axioms escape_of_growth
#print axioms moving_deficit
end
end Erdos478.CollisionPatterns
