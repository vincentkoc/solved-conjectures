import HosoyaDeterminantRowDivisors
import Mathlib.Order.Filter.Cofinite

/-! Distinct large prime indices furnish distinct, eventually large
prime divisors of the Fibonacci factors forced into a column. -/
namespace Arxiv.«2211.10788».DeterminantRows

def witness (q : ℕ) := (Nat.fib q).minFac

theorem witness_prime {q : ℕ} (large : 5≤q) : (witness q).Prime := by
  apply Nat.minFac_prime
  have := Nat.le_fib_self large
  omega

theorem witness_injective {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (large : 5≤q)
    (same : witness q=witness r) : q=r := by
  by_contra ne
  have eq := Nat.eq_one_of_dvd_coprimes (different_fib_primes qp rp ne) (Nat.minFac_dvd (Nat.fib q))
    (show witness q∣Nat.fib r by rw [same];exact Nat.minFac_dvd _)
  exact (witness_prime large).ne_one eq

theorem large_witnesses (B : ℕ) : ∃ C : ℕ, ∀ q>C, q.Prime → B<witness q := by
  let bad : Set ℕ := {q | 5≤q ∧ q.Prime ∧ witness q≤B}
  have inj : Set.InjOn witness bad := fun _ h _ k eq => witness_injective h.2.1 k.2.1 h.1 eq
  have maps : Set.MapsTo witness bad (Set.Iic B) := fun _ h => h.2.2
  obtain ⟨c,hc⟩ := (Set.Finite.of_injOn maps inj (Set.finite_Iic B)).bddAbove
  refine ⟨max 5 c,fun q big prime => ?_⟩
  by_contra! le
  have := hc (show q∈bad from ⟨by omega,prime,le⟩)
  omega

theorem witness_cell {a b q : ℕ} (row : q∣a+b+3) (hit : q∣a+1 ∨ q∣a+2) :
    witness q∣cell a b := (Nat.minFac_dvd _).trans (cell_factor row hit)

#print axioms large_witnesses
#print axioms witness_cell
end Arxiv.«2211.10788».DeterminantRows
