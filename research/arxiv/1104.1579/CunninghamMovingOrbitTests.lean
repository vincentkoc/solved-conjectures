import CunninghamMovingSeedDeviations
import CunninghamPrimeProjectionApproximation
import CunninghamPrivateFactorSurplus

/-! A lower test for private factors and an upper test for all factors,
at every positive site of the two canonical recurrences. -/
namespace CunninghamChain.OrbitConcentration
open Finset Real OrbitMoments PrivateFactors
open scoped Classical
noncomputable section

abbrev SiteTest := (Bool×Bool)×ℕ

def tests (H : ℕ) : Finset SiteTest :=
  ((univ : Finset Bool) ×ˢ (univ : Finset Bool)) ×ˢ Icc 1 H

def testModuli (H y : ℕ) (z : SiteTest) := if z.1.1 then moduli H y else admissible z.1.2 z.2 y

def testRoot (z : SiteTest) := residue z.1.2 z.2

theorem test_card (H : ℕ) : (tests H).card=4*H := by simp [tests,Nat.card_Icc]

theorem test_subset (H y : ℕ) (z : SiteTest) : testModuli H y z⊆y.primesLE := by
  unfold testModuli
  split <;> exact filter_subset ..

theorem test_unit (H y : ℕ) {z : SiteTest} (hz : z∈tests H) {q : ℕ} (hq : q∈testModuli H y z) :
    IsUnit (testRoot z q) := by
  have hi := (mem_product.mp hz).2
  unfold testModuli at hq
  split at hq
  · exact residue_unit z.1.2 (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2 (mem_filter.mp hq).2
  · exact (mem_filter.mp hq).2

def outliers (x H : ℕ) (W : ℝ) :=
  deficient x H (loglogN x-W) ∪ surplus x H (loglogN x+W)

theorem test_cover (x H y D : ℕ) (W : ℝ) (hy : 1<y)
    (size : ∀ p∈x.primesLE,∀ b : Bool,∀ i≤H,site b p i≤y^D)
    (lo : loglogN x-W/2 ≤ mass (moduli H y))
    (up : mass y.primesLE+D+2≤ loglogN x+W/2) :
    outliers x H W⊆(tests H).biUnion fun z => deviations x (testModuli H y z) (testRoot z) (W/2) := by
  intro p hp
  rcases mem_union.mp hp with low | high
  · simp only [deficient,mem_filter] at low
    obtain ⟨px,b,i,hi,bad⟩ := low
    let z : SiteTest := ((true,b),i)
    have hz : z∈tests H := mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hi⟩
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨px,?_⟩⟩
    have small := (site_sandwich H y D b (Nat.mem_primesLE.mp px).2 hi hy (size p px b i (mem_Icc.mp hi).2)).1
    change W/2≤|siteScore H y b i p-mass (moduli H y)|
    linarith [neg_abs_le (siteScore H y b i p-mass (moduli H y))]
  · simp only [surplus,mem_filter] at high
    obtain ⟨px,b,i,hi,bad⟩ := high
    let z : SiteTest := ((false,b),i)
    have hz : z∈tests H := mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hi⟩
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨px,?_⟩⟩
    have upper := all_factors_le (Nat.mem_primesLE.mp px).2 hy b (size p px b i (mem_Icc.mp hi).2)
    have ml : mass (admissible b i y)≤ mass y.primesLE :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
    have eq : score (admissible b i y) (singletonTest (residue b i)) p=hits b i y p := by
      simp [score,singletonTest,hits,indicator]
    change W/2≤|score (admissible b i y) (singletonTest (residue b i)) p-mass (admissible b i y)|
    rw [eq]
    linarith [le_abs_self (hits b i y p-mass (admissible b i y))]

#print axioms test_cover
end
end CunninghamChain.OrbitConcentration
