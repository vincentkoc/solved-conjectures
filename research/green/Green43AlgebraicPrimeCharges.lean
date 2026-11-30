import FormalConjectures.GreensOpenProblems.«43»

/-! # Distinct prime charges in one row of a polynomial sieve -/

namespace Green43AlgebraicPrimeCharges

open Finset Polynomial
open scoped Classical

/-- Primes from the chosen family whose assigned residue contains the integer. -/
def hits (S : Finset ℕ) (a : ℕ → ℤ) (n : ℤ) : Finset ℕ :=
  S.filter fun p => (p : ℤ) ∣ n - a p

theorem eval_divisible (F : ℤ[X]) {p : ℕ} {x y : ℤ}
    (residue : (p : ℤ) ∣ x - y) (root : (p : ℤ) ∣ F.eval y) :
    (p : ℤ) ∣ F.eval x := by
  have diff := residue.trans (sub_dvd_eval_sub x y F)
  simpa using dvd_add diff root

theorem product_dvd (F : ℤ[X]) (S : Finset ℕ) (a : ℕ → ℤ)
    (prime : ∀ p ∈ S, p.Prime) (fit : ∀ p ∈ S, (p : ℤ) ∣ F.eval (a p)) (n : ℤ) :
    (∏ p ∈ hits S a n, p) ∣ (F.eval n).natAbs := by
  apply prod_primes_dvd
  · intro p hp
    exact (prime p (mem_filter.mp hp).1).prime
  · intro p hp
    obtain ⟨hS, hd⟩ := mem_filter.mp hp
    exact Int.natCast_dvd.mp (eval_divisible F hd (fit p hS))

theorem log_charge (F : ℤ[X]) (S : Finset ℕ) (a : ℕ → ℤ)
    (prime : ∀ p ∈ S, p.Prime) (fit : ∀ p ∈ S, (p : ℤ) ∣ F.eval (a p))
    {n : ℤ} (hn : F.eval n ≠ 0) :
    ∑ p ∈ hits S a n, Real.log p ≤ Real.log (F.eval n).natAbs := by
  have pos : 0 < (F.eval n).natAbs := Int.natAbs_pos.mpr hn
  have pp (p : ℕ) (hp : p ∈ hits S a n) : 0 < (p : ℝ) := by
    exact_mod_cast (prime p (mem_filter.mp hp).1).pos
  rw [← Real.log_prod (fun p hp => (pp p hp).ne')]
  apply Real.log_le_log (prod_pos pp)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd pos (product_dvd F S a prime fit n)

theorem root_count (F : ℤ[X]) (nonzero : F ≠ 0) (I : Finset ℤ) :
    (I.filter fun n => F.eval n = 0).card ≤ F.natDegree := by
  apply card_le_degree_of_subset_roots
  intro n hn
  exact (mem_roots nonzero).mpr (mem_filter.mp hn).2

end Green43AlgebraicPrimeCharges

#print axioms Green43AlgebraicPrimeCharges.hits
#print axioms Green43AlgebraicPrimeCharges.eval_divisible
#print axioms Green43AlgebraicPrimeCharges.product_dvd
#print axioms Green43AlgebraicPrimeCharges.log_charge
#print axioms Green43AlgebraicPrimeCharges.root_count
