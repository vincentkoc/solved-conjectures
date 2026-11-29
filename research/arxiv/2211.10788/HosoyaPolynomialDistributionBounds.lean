import HosoyaPolynomialMissingFraction

/-! Counting inequalities for the distribution of missing polynomial prime
divisors at every threshold and uniformly in the offset. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Polynomial Finset
open scoped Classical
noncomputable section

def empiricalCDF (X : ℕ) (v : ℕ→ℕ) (t : ℝ) :=
  (((range X).filter fun n => (v n:ℝ)≤t).card:ℝ)/X

theorem cdf_compare (f : ℤ[X]) (fn : f≠0) (d : ℕ) (dp : 0<d) :
    ∃ C : ℝ, 0≤C ∧ ∀ r X : ℕ, 2≤X → ∀ t L : ℝ, 0<L →
      empiricalCDF X (factorCount f) t ≤ empiricalCDF X (missingCount f r d) t ∧
      empiricalCDF X (missingCount f r d) t ≤ empiricalCDF X (factorCount f) (t+L)+C/L := by
  obtain ⟨C,cn,mean⟩ := shared_prime_mean_bound f fn d dp
  refine ⟨C,cn,?_⟩
  intro r X xp t L lp
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro n hn
    obtain ⟨mem,lim⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,(by exact_mod_cast (Nat.le_add_right ..).trans (partition_count f r d n).le :
      (missingCount f r d n:ℝ)≤factorCount f n).trans lim⟩
  · let S := (range X).filter fun n => (missingCount f r d n:ℝ)≤t
    let A := (range X).filter fun n => (factorCount f n:ℝ)≤t+L
    have sub : S ⊆ A ∪ crowded f r d X L := by
      intro n hn
      obtain ⟨mem,lim⟩ := mem_filter.mp hn
      by_cases big : L≤((sharedPrimes f r d n).card:ℝ)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,big⟩)
      · have eq : (missingCount f r d n:ℝ)+(sharedPrimes f r d n).card=factorCount f n := by
          exact_mod_cast partition_count f r d n
        exact mem_union_left _ (mem_filter.mpr ⟨mem,by linarith⟩)
    have bound := crowded_bound (by omega : 0<X) lp (mean r X xp)
    change (S.card:ℝ)/X≤(A.card:ℝ)/X+C/L
    calc
      _ ≤ ((A.card:ℝ)+(crowded f r d X L).card)/X := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_le_card sub).trans (card_union_le ..)
      _ ≤ _ := by rw [add_div];linarith

#print axioms cdf_compare
end
end Arxiv.«2211.10788».PolynomialEscape
