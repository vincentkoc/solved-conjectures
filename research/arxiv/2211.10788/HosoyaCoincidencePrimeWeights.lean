import Mathlib

/-! The larger sieve charges the common prime moduli of two distinct entries to their distance. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset Real
open scoped Classical
noncomputable section

def matched (p u v : ℕ) : ℝ := if u ≡ v [MOD p] then 1 else 0

private theorem ordered_weight {X Q u v : ℕ} (small : v<X) (lt : u<v) :
    ∑ p∈Q.primesLE,matched p u v*log p ≤ log X := by
  let D := Q.primesLE.filter fun p => u ≡ v [MOD p]
  have divides : (∏ p∈D,p)∣v-u := by
    apply prod_dvd_of_isRelPrime
    · intro a ha b hb ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primesLE (mem_filter.mp ha).1)
        (Nat.prime_of_mem_primesLE (mem_filter.mp hb).1)).mpr ne)
    · exact fun p hp => (Nat.modEq_iff_dvd' lt.le).mp (mem_filter.mp hp).2
  have pos : 0<∏ p∈D,p := prod_pos fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
  have bound : (∏ p∈D,p)≤X := (Nat.le_of_dvd (by omega) divides).trans (by omega)
  have sum : (∑ p∈Q.primesLE,matched p u v*log p)=∑ p∈D,log p := by
    simp [D,matched,sum_filter,ite_mul]
  rw [sum,←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).ne_zero)]
  rw [←Nat.cast_prod]
  apply log_le_log
  · exact_mod_cast pos
  · exact_mod_cast bound

theorem pair_weight {X Q u v : ℕ} (hu : u<X) (hv : v<X) :
    ∑ p∈Q.primesLE,matched p u v*log p ≤
      log X + (if u=v then ∑ p∈Q.primesLE,log p else 0) := by
  rcases lt_trichotomy u v with less|rfl|more
  · simpa [less.ne] using ordered_weight (Q:=Q) hv less
  · simp [matched,Nat.ModEq.refl,log_natCast_nonneg]
  · have same (p : ℕ) : matched p u v=matched p v u := by
      by_cases h : u ≡ v [MOD p]
      · simp [matched,h,h.symm]
      · simp [matched,h,show ¬v ≡ u [MOD p] from fun e => h e.symm]
    rw [sum_congr rfl (g:=fun p => matched p v u*log p) (fun p _ => by rw [same])]
    simpa [more.ne'] using ordered_weight (Q:=Q) hu more

#print axioms pair_weight
end
end Arxiv.«2211.10788».HosoyaLargerSieve
