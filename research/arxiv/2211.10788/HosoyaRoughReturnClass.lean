import LucasFibonacciPrimeIndices

/-! A common residue class in which the upper sequence avoids all small prime factors. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

private theorem small_period : Function.Periodic (fun n => lucasFibonacciSum n % 30) 120 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => change lucasFibonacciSum 120%30=lucasFibonacciSum 0%30
            simp only [lucasFibonacciSum,←Nat.fastFib_eq]; decide +kernel
  | one => change lucasFibonacciSum 121%30=lucasFibonacciSum 1%30
           simp only [lucasFibonacciSum,←Nat.fastFib_eq]; decide +kernel
  | more n h₀ h₁ =>
    change lucasFibonacciSum (n+2+120)%30=lucasFibonacciSum (n+2)%30
    rw [show n+2+120=(n+120)+2 by omega,
      lucas_fibonacci_sum_recurrence (n+120),lucas_fibonacci_sum_recurrence n]
    have h : (n+120)+1=(n+1)+120 := by omega
    rw [h]
    exact Nat.ModEq.add h₁ h₀

theorem upper_common_period {y L : ℕ}
    (minus : ∀ p ∈ y.primesLE, 5<p → p-1 ∣ L)
    (plus : ∀ p ∈ y.primesLE, 5<p → p+1 ∣ L) {p : ℕ} (mem : p∈y.primesLE) :
    Function.Periodic (fun n => lucasFibonacciSum n%p) (120*L^2) := by
  have hp := Nat.prime_of_mem_primesLE mem
  by_cases small : p≤5
  · have ds : p ∣ 30 := by interval_cases p <;> first | decide | norm_num at hp
    intro n
    have h := small_period.nat_mul (L^2) n
    change lucasFibonacciSum (n+L^2*120) ≡ lucasFibonacciSum n [MOD 30] at h
    change lucasFibonacciSum (n+120*L^2) ≡ lucasFibonacciSum n [MOD p]
    simpa only [Nat.mul_comm (L^2) 120] using h.of_dvd ds
  have large : 5<p := by omega
  have eq : p*p-1=(p-1)*(p+1) := by
    have one := Nat.sub_add_cancel hp.one_le
    have sq : 1≤p*p := by have := hp.two_le;nlinarith
    nlinarith only [one,Nat.sub_add_cancel sq,congrArg (fun i => i*p) one]
  have div : p*p-1 ∣ 120*L^2 := by
    rw [eq]
    apply dvd_trans (Nat.mul_dvd_mul (minus p mem large) (plus p mem large))
    rw [←sq]
    exact dvd_mul_left ..
  obtain ⟨v,hv⟩ := div
  have primePeriod : Function.Periodic (fun n => lucasFibonacciSum n%p) (p*p-1) := upper_quadratic_field_period hp large
  have per := primePeriod.nat_mul v
  rw [hv,Nat.mul_comm (p*p-1) v]
  exact per

theorem upper_avoids_small_primes {y L n : ℕ} (hn : 120*L^2 ∣ n)
    (minus : ∀ p ∈ y.primesLE, 5<p → p-1 ∣ L)
    (plus : ∀ p ∈ y.primesLE, 5<p → p+1 ∣ L) :
    ∀ p ∈ y.primesLE, ¬p ∣ lucasFibonacciSum n := by
  intro p mem bad
  obtain ⟨v,hv⟩ := hn
  have h := (upper_common_period minus plus mem).nat_mul v 0
  change lucasFibonacciSum (0+v*(120*L^2)) ≡ lucasFibonacciSum 0 [MOD p] at h
  rw [Nat.zero_add,Nat.mul_comm v,←hv,lucas_fibonacci_sum_zero] at h
  exact (Nat.prime_of_mem_primesLE mem).not_dvd_one
    (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))

#print axioms upper_common_period
#print axioms upper_avoids_small_primes
end Arxiv.«2211.10788».RoughReturns
