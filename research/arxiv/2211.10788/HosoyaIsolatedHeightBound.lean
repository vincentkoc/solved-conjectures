import HosoyaShortTargetNorms
import HosoyaIndexTailFactors

/-! A quadratic bound on all exceptional primes from short input indices or short target orders. -/
namespace Arxiv.«2211.10788».IsolatedPrimeDensity
open Finset IndexDivisors
noncomputable section

def witness (n : ℕ) := lucasFibonacciSum n*targetNorm n
def shortFactors (R : ℕ) := (Icc 1 R).biUnion fun n => (witness n).primeFactors

theorem upper_height (n : ℕ) : lucasFibonacciSum n≤2^(n+3) := by
  have first := fib_le_two_pow n
  have second := fib_le_two_pow (n+2)
  rw [pow_add] at second
  simp only [lucasFibonacciSum,pow_add, Nat.reducePow] at *
  omega

theorem witness_pos {n : ℕ} (hn : 0<n) : 0<witness n := by
  have h := Nat.fib_pos.mpr (by omega : 0<n+2)
  exact Nat.mul_pos (by unfold lucasFibonacciSum;omega) (norm_positive hn)

theorem witness_height {n : ℕ} (hn : 0<n) : witness n≤2^(14*n) := by
  have norm : targetNorm n ≤ 2^(7*n+3) := (Nat.sub_le ..).trans (trace_height n).1
  have prod := Nat.mul_le_mul (upper_height n) norm
  rw [←pow_add] at prod
  exact prod.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem shortFactors_card (R : ℕ) : (shortFactors R).card ≤ 14*R^2 := by
  calc
    _ ≤ ∑ n∈Icc 1 R,(witness n).primeFactors.card := card_biUnion_le
    _ ≤ ∑ _n∈Icc 1 R,14*R := by
      apply sum_le_sum
      intro n hn
      have bounds := mem_Icc.mp hn
      have h := factor_card_weight (h:=1) (witness_pos bounds.1) (witness_height bounds.1)
        (witness n).primeFactors (Subset.refl _) (fun p hp => by simpa using (Nat.prime_of_mem_primeFactors hp).two_le)
      simpa using (h.trans (Nat.mul_le_mul_left 14 bounds.2))
    _ = _ := by simp [Nat.card_Icc,pow_two];ring

theorem mem_shortFactors {p n R : ℕ} (pr : p.Prime) (hn : 0<n) (le : n≤R)
    (hit : p∣lucasFibonacciSum n ∨ p∣targetNorm n) : p∈shortFactors R := by
  refine mem_biUnion.mpr ⟨n,mem_Icc.mpr ⟨hn,le⟩,Nat.mem_primeFactors.mpr ⟨pr,?_,(witness_pos hn).ne'⟩⟩
  exact pr.dvd_mul.mpr hit

#print axioms witness_height
#print axioms shortFactors_card
end
end Arxiv.«2211.10788».IsolatedPrimeDensity
