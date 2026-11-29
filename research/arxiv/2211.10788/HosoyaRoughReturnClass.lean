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

theorem upper_avoids_small_primes {y L n : ℕ} (hn : 120*L^2 ∣ n)
    (minus : ∀ p ∈ y.primesLE, 5<p → p-1 ∣ L)
    (plus : ∀ p ∈ y.primesLE, 5<p → p+1 ∣ L) :
    ∀ p ∈ y.primesLE, ¬p ∣ lucasFibonacciSum n := by
  intro p mem
  have hp := Nat.prime_of_mem_primesLE mem
  have nn : lucasFibonacciSum n ≡ 1 [MOD p] := by
    by_cases small : p≤5
    · have ds : p ∣ 30 := by
        interval_cases p <;> first | decide | norm_num at hp
      have div : 120∣n := (dvd_mul_right ..).trans hn
      obtain ⟨v,hv⟩ := div
      have H := small_period.nat_mul v 0
      have E : lucasFibonacciSum n ≡ 1 [MOD 30] := by
        change lucasFibonacciSum (0+v*120)%30=lucasFibonacciSum 0%30 at H
        rw [Nat.zero_add,Nat.mul_comm v,←hv,lucas_fibonacci_sum_zero] at H
        exact H
      exact E.of_dvd ds
    · have large : 5<p := by omega
      have eq : p*p-1=(p-1)*(p+1) := by
        have hp' := Nat.sub_add_cancel hp.one_le
        have hsq : 1≤p*p := by have := hp.two_le;nlinarith
        nlinarith only [hp',Nat.sub_add_cancel hsq,congrArg (fun i => i*p) hp']
      have dv : p*p-1 ∣ n := by
        rw [eq]
        apply dvd_trans (Nat.mul_dvd_mul (minus p mem large) (plus p mem large))
        rw [←sq]
        exact (dvd_mul_left ..).trans hn
      obtain ⟨v,hv⟩ := dv
      have per : Function.Periodic (fun k => lucasFibonacciSum k % p) (p*p-1) :=
        upper_quadratic_field_period hp large
      have H := per.nat_mul v 0
      change lucasFibonacciSum (0+v*(p*p-1))%p=lucasFibonacciSum 0%p at H
      rw [Nat.zero_add,Nat.mul_comm v,←hv,lucas_fibonacci_sum_zero] at H
      exact H
  intro bad
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
    (nn.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))

#print axioms upper_avoids_small_primes
end Arxiv.«2211.10788».RoughReturns
