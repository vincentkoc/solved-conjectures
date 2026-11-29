import Erdos478SeparatedMirrorHalves
import Erdos478WilsonCollisionStarts

/-! Explicit prime size separates bounded-gap collision intervals and forces their two half counts. -/
namespace Erdos478.RobustHalves
open Finset PrimeSpacing

theorem separated_of_large {p K H i j k l : ℕ} (prime : p.Prime)
    (size : (H + 2 * K + 2) ^ (K * K) < p)
    (a : Collision p i k) (b : Collision p j l) (ak : k ≤ K) (bk : l ≤ K)
    (order : i ≤ j) (ne : (i,k) ≠ (j,l)) : i + k + H < j := by
  by_contra! near
  have dist : j - i ≤ H + K := by omega
  have div := oriented_divides prime a b order ne
  have positive := factor_pos a.2.1 b.2.1 (j - i)
  have bound := factor_bound a.2.1 b.2.1 ak bk dist
  rw [show H + K + K + 2 = H + 2 * K + 2 by omega] at bound
  exact size.not_ge ((Nat.le_of_dvd positive div).trans bound)

theorem prime_half_counts {p h q K H : ℕ} [Fact p.Prime]
    (odd : p = 2 * h + 1) (pos : 0 < q) (cap : 2 * q ≤ K)
    (size : (H + 2 * K + 2) ^ (K * K) < p) (fac : (2*q).factorial < p)
    (count : (starts (2*q) p).card = 2*q) :
    ((starts (2*q) p).filter (fun i => i + 2*q < h)).card = q ∧
    ((starts (2*q) p).filter (fun i => h < i)).card = q ∧
    ∀ i ∈ starts (2*q) p, i + 2*q < h ∨ h < i := by
  apply mirror_half_counts _ h (2*q) q count
  · intro i hi
    have := (mem_starts.mp hi).2.2.1
    omega
  · intro i hi
    have mem := reflect_start (by omega : 2 ≤ 2*q) (even_two_mul q) fac hi
    rwa [show p - 1 = 2 * h by omega] at mem
  · intro i hi j hj lt
    have far := separated_of_large Fact.out size (mem_starts.mp hi) (mem_starts.mp hj)
      cap cap lt.le (fun same => lt.ne (Prod.mk.inj same).1)
    omega

#print axioms separated_of_large
#print axioms prime_half_counts
end Erdos478.RobustHalves
