import Mathlib

/-! Euler cost of omitting the characteristic two and the prime factors of a progression step. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

def excludedPrimes (z M : ℕ) := z.primesLE.filter (fun q => q=2 ∨ q∣M)

theorem excluded_euler_bound {M : ℕ} (hm : 0<M) (z : ℕ) :
    (∏ q∈excludedPrimes z M,(1-1/(q:ℝ))⁻¹)≤2*((M:ℝ)/M.totient) := by
  let f (q : ℕ) : ℝ := (1-1/(q:ℝ))⁻¹
  have local_one (q : ℕ) (hp : q.Prime) : 1≤f q := by
    have h : 1<(q:ℝ) := by exact_mod_cast hp.one_lt
    exact (one_le_inv₀ (sub_pos.mpr ((div_lt_one (by linarith)).mpr h))).mpr (sub_le_self _ (by positivity))
  have hp' (q : ℕ) (hq : q∈insert 2 M.primeFactors) : q.Prime := by
    rcases mem_insert.mp hq with rfl|h
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors h
  have subset : excludedPrimes z M ⊆ insert 2 M.primeFactors := by
    intro q h
    obtain ⟨hprime,h⟩ := mem_filter.mp h
    rcases h with rfl|hd
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hprime,hd,hm.ne'⟩)
  have up : ∏ q∈excludedPrimes z M,f q ≤ ∏ q∈insert 2 M.primeFactors,f q :=
    prod_le_prod_of_subset_of_one_le subset (fun q h => (zero_le_one.trans (local_one q
      (Nat.prime_of_mem_primesLE (mem_filter.mp h).1)))) (fun q h _ => local_one q (hp' q h))
  have ratio : (M:ℝ)/M.totient=∏ q∈M.primeFactors,f q := by
    have eq := congrArg (Rat.cast : ℚ→ℝ) (Nat.totient_eq_mul_prod_factors M)
    push_cast at eq
    have nz : (∏ q∈M.primeFactors, (1-(q:ℝ)⁻¹))≠0 := (prod_pos (fun q h => sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt)))).ne'
    simp only [f,one_div,prod_inv_distrib]
    rw [eq]
    field_simp [nz,show (M:ℝ)≠0 by exact_mod_cast hm.ne']
  change (∏ q∈excludedPrimes z M,f q)≤_
  apply up.trans
  rw [ratio]
  by_cases h : 2∈M.primeFactors
  · rw [insert_eq_of_mem h]
    have h0 := prod_nonneg (s:=M.primeFactors) (f:=f)
      (fun q hq => zero_le_one.trans (local_one q (Nat.prime_of_mem_primeFactors hq)))
    linarith
  · rw [prod_insert h,show f 2=2 by norm_num [f]]

#print axioms excluded_euler_bound
end Arxiv.«2211.10788».PrimeRotation
