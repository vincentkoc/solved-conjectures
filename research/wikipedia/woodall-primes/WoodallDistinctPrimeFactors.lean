import WoodallMissingDivisors
import WoodallDisjointSieves

/-! # Scarcity of Woodall terms with few distinct prime factors -/

open Finset Filter
open scoped Topology
namespace WoodallPrimes.ResidueDistribution

theorem woodall_pos {n : ℕ} (hn : 0 < n) : 0 < woodall n := by
  have h2 : 2 ≤ 2^n := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ n from hn)
  have h := Nat.mul_le_mul (show 1 ≤ n from hn) h2
  unfold woodall
  omega

def fewFactors (K D A N : ℕ) :=
  (range N).filter (fun i => (woodall (D*i+A)).primeFactors.card ≤ K)

theorem missed_sieve {K D A N : ℕ} (hA : 0 < A) (W : Fin (K+1) → Finset Nat.Primes)
    (hdis : Pairwise (fun i j => Disjoint (W i) (W j))) :
    (fewFactors K D A N).card ≤ ∑ j, (missing (W j) D A N).card := by
  classical
  refine (card_le_card (t:=Finset.univ.biUnion (fun j => missing (W j) D A N)) ?_).trans card_biUnion_le
  intro i hi
  obtain ⟨hiN,hfew⟩ := mem_filter.mp (show i ∈ fewFactors K D A N from hi)
  by_contra h
  have hex (j : Fin (K+1)) : ∃ p ∈ W j, (p:ℕ) ∣ woodall (D*i+A) := by
    by_contra! hn
    exact h (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hiN,hn⟩⟩)
  choose f hf hdvd using hex
  let v := woodall (D*i+A)
  have hv : v ≠ 0 := (woodall_pos (by omega : 0 < D*i+A)).ne'
  let F : Fin (K+1) → {p // p ∈ v.primeFactors} := fun j =>
    ⟨f j,Nat.mem_primeFactors.mpr ⟨(f j).prop,hdvd j,hv⟩⟩
  have inj : Function.Injective F := by
    intro i j hij
    by_contra hn
    have he : f i=f j := Subtype.ext (congrArg (fun x : {p : ℕ // p ∈ v.primeFactors} => x.val) hij)
    exact Finset.disjoint_left.mp (hdis hn) (hf i) (he ▸ hf j)
  have hcard := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  change v.primeFactors.card ≤ K at hfew
  omega

/-- For every fixed stride and every sequence of translated positive starting indices,
the proportion giving at most K distinct prime divisors tends to zero. -/
theorem few_factors_density (K : ℕ) {D : ℕ} (hD : 0 < D) (A : ℕ → ℕ) (hA : ∀ N, 0 < A N) :
    Tendsto (fun N : ℕ => ((fewFactors K D (A N) N).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (by positivity))
  · intro ε hε
    have hK : (0:ℝ) < K+1 := by positivity
    obtain ⟨W,hW,hdis⟩ := disjoint_sieves (K+1) (forbidden D) (div_pos hε hK)
    let w := fun j : Fin (K+1) => ((modulus (W j)).totient:ℝ)/modulus (W j)
    have htot : ∑ j, w j < ε := calc
      _ < ∑ _j : Fin (K+1), ε/((K:ℝ)+1) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hW j).2
      _ = ε := by simp; field_simp
    have ht : Tendsto (fun N : ℕ => ∑ j : Fin (K+1), ((missing (W j) D (A N) N).card:ℝ)/N)
        atTop (𝓝 (∑ j, w j)) := by
      apply tendsto_finsetSum
      intro j _
      exact missing_density hD (hW j).1 A hA
    filter_upwards [(tendsto_order.mp ht).2 _ htot] with N hN
    apply lt_of_le_of_lt _ hN
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast missed_sieve (N:=N) (D:=D) (hA N) W hdis

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.woodall_pos
#print axioms WoodallPrimes.ResidueDistribution.missed_sieve
#print axioms WoodallPrimes.ResidueDistribution.few_factors_density
