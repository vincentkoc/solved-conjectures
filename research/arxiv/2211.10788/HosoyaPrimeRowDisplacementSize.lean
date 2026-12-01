import HosoyaPrimeRowLucasTrace
import HosoyaPrimeRowFibonacciGap

/-! The displacement of any number in the physical row's Fibonacci gap
forces the recovered index to be in the physical half-row. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem trace_monotone_tail : Monotone fun n=>traceLucas (n+1) := by
  apply monotone_nat_of_le_succ
  intro n
  change traceLucas (n+1)  ≤  traceLucas (n+2)
  rw [trace_succ]
  linarith [trace_positive n]

theorem four_trace (n : ℕ) (hn : 2 ≤ n) : 5*(fib (n+1):ℤ) < 4*traceLucas n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw [show 2+k=k+2 by omega]
  have eq:=fib_add_two (n:=k+1)
  have e:=fib_add_two (n:=k)
  have mono:=fib_mono (show k ≤ k+1 by omega)
  have pos:=fib_pos.mpr (show 0 < k+1 by omega)
  unfold traceLucas
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem gap_displacement {r p : ℕ} (hr : 6 ≤ r) (lo : fib r < p) (hi : p < fib (r+1)) :
    |traceLucas (r+2)-5*(p:ℤ)| < 2*traceLucas (r-1) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  simp only [Nat.succ_sub_one]
  rw [show n+1+2=n+3 by omega,trace_three,abs_lt]
  have h:=four_trace n (by omega)
  have lt:=fib_lt_fib_succ (show 2 ≤ n by omega)
  have recn:=fib_add_two (n:=n)
  change p < fib (n+2) at hi
  change fib (n+1)<p at lo
  constructor <;> push_cast at * <;> linarith

theorem trace_prime_to_five (d : ℕ) : ¬(5:ℤ)∣traceLucas d := by
  rintro ⟨z,h⟩
  have e:=lucas_norm d
  rw [h] at e
  rcases neg_one_pow_eq_or ℤ d with s|s  <;> rw [s] at e  <;>
    have dvd : (5:ℤ)∣4 := by first
      | exact ⟨5*z^2-(fib d:ℤ)^2,by linarith only [e]⟩
      | exact ⟨(fib d:ℤ)^2-5*z^2,by linarith only [e]⟩
  all_goals exact (by decide : ¬(5:ℤ)∣4) dvd

#print axioms gap_displacement
end Arxiv.«2211.10788».DeterminantRows
